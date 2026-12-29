import HLVSection
import HLMarginCore
import HLCompare
import HLATransport
import HLAYExtract
import HLYPhysicalBudget

/-! Simultaneous sampled-minor and Gram transfer for all ten residual row choices.
The hypothesis on the normalized states is explicitly coordinatewise.
For Pa the separate f coordinates can be large, and for Me the
separate a, c and f coordinates can be large. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (RightMove moved_gram)
namespace PaperII.LAChart

def TyWindow : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Pa, ε, B, h => Close .Pa ε B h
  | .Me, ε, B, h => MixedClose ε B h
  | m, ε, _, h => ∀ i j, |h i j - modelStates m i j| ≤ ε

theorem stable_windows (hTable : CorrectTable) :
    ∃ k : Model → ℕ, ∀ (c : Model) (P : ℝ), 2 ≤ P → ∀ B : ℝ, 0 < B →
      ∀ h : Fin c.m → Gp, TyWindow c (P^(k c))⁻¹ B h → expected c / 2 ≤ |volume c h| := by
  suffices h : ∀ c : Model, ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B →
      ∀ h : Fin c.m → Gp, TyWindow c (P^k)⁻¹ B h → expected c / 2 ≤ |volume c h| from
    Classical.axiomOfChoice h
  intro m
  obtain ⟨k,hk⟩ := center_window hTable m
  cases m
  case Pa => exact Pa_margin hTable
  case Me => exact Me_margin hTable
  all_goals exact ⟨k,fun P hp _ _ h h' => hk P hp h h'⟩

theorem stable_sampling (hTable : PaperII.LRChart.CorrectTable) (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (c : Model) (H U V W B E x y z Δ : ℝ) (h : Fin c.m → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (c.first H U W) x → AxisBounds B (c.middle H U W) y →
      AxisBounds B (c.third H V W) z → TyWindow c (P^(k c))⁻¹ E h →
      Δ*2^7800*B^7000 ≤ c.gain H U V W →
      Minor 11 Δ (signedNodes c x y z h l) ∧
      ∀ p : Tuple (c.m-1), (∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)) →
        Alternative 11 P Δ β p := by
  obtain ⟨k,hk⟩ := stable_windows hTable
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨k,n,?_⟩
  intro P β hP hβ c H U V W B E x y z Δ h l hH hU hV hW hB hE hx hy hz hw hΔ
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold c hH hU hV hW hB hx hy hz hΔ
  have hm := signed_minor hTable c hx' hy' hz' h l (hk c P hP E hE h hw) hg
  exact ⟨hm, fun p hp => Or.inr ⟨_,hm,hn P β hP hβ p _ hp⟩⟩

#print axioms stable_windows
#print axioms stable_sampling
end PaperII.LAChart
end

/-! The constant-rate triangular paths for the normalized tests.
The six entries are ordered A, C, Tx, D, Ty, Tz. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart.Triangular

def field : Model → Gp
  | .Mf => ![1,0,0,0,0,1]
  | .Pf => ![0,1,0,0,0,1]
  | .Pa => ![2,0,0,0,1,0]
  | .Me => ![0,1,0,0,1,0]
  | .Le => ![1,0,0,1,1,0]
  | .Md => ![0,0,1,1,0,1]
  | .Cf | .Ce | .Cb | .Cd => ![1,0,0,1,0,1]

def path (v : Gp) (t : ℝ) : Gp :=
  ![t*v 0,t*v 1+t^2/2*(v 0*v 3),
    t*v 2+t^2/2*(v 0*v 4+v 1*v 5)+t^3/6*(v 0*v 3*v 5),
    t*v 3,t*v 4+t^2/2*(v 3*v 5),t*v 5]

def Flow (g r : ℝ → Gp) := g 0 = 0 ∧ ∀ t ∈ Set.Icc (0:ℝ) 4,
  HasDerivWithinAt g (originalUpperBodyVelocity (g t) (r t)) (Set.Icc (0:ℝ) 4) t

theorem constant_flow (v : Gp) : Flow (path v) (fun _ => v) := by
  constructor
  · ext i
    fin_cases i <;> simp [path]
  intro t _
  have h (x : ℝ) := (hasDerivAt_id' t).mul_const x
  have h₂ (x : ℝ) := (((hasDerivAt_id' t).pow 2).div_const 2).mul_const x
  have h₃ (x : ℝ) := (((hasDerivAt_id' t).pow 3).div_const 6).mul_const x
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [path,originalUpperBodyVelocity] using h (v 0)
  · convert (h (v 1)).add (h₂ (v 0*v 3)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · convert ((h (v 2)).add (h₂ (v 0*v 4+v 1*v 5))).add (h₃ (v 0*v 3*v 5)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · simpa [path,originalUpperBodyVelocity] using h (v 3)
  · convert (h (v 4)).add (h₂ (v 3*v 5)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · simpa [path,originalUpperBodyVelocity] using h (v 5)

theorem field_le (m : Model) (j : Fin 6) : |field m j| ≤ 2 := by
  cases m <;> fin_cases j <;> norm_num [field]

theorem samples (m : Model) (i : Fin m.m) :
    path (field m) i.val = modelStates m i := by
  ext j
  cases m <;> fin_cases j <;>
    simp [path,field,modelStates,modelStatesQ,normalizedStateQ]
  all_goals ring

theorem node (m : Model) (i : Fin m.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have h : m.m ≤ 5 := by cases m <;> decide
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show i.val ≤ 4 by omega)⟩

#print axioms constant_flow
#print axioms field_le
#print axioms samples
#print axioms node
end PaperII.LAChart.Triangular
end

/-! Trim only coordinates which are allowed to vary independently.
The two extra dilations have determinant character one. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (diagonalState diagonal_deriv)
namespace PaperII.LAChart.Triangular

def trim : Model → ℝ → Fin 3 → ℝ
  | .Pa,s => ![1,1,s]
  | .Me,s => ![s,1,s]
  | _,_ => ![1,1,1]

theorem trim_ne (m : Model) {s : ℝ} (hs : 0 < s) (i : Fin 3) : trim m s i ≠ 0 := by
  cases m <;> fin_cases i <;> simp [trim,hs.ne']

variable {g r : ℝ → Gp} {ε E x : ℝ}

theorem Flow.diagonal (hg : Flow g r) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    Flow (fun t => diagonalState s (g t)) (fun t => diagonalState s (r t)) := by
  refine ⟨?_,fun t ht => diagonal_deriv s hs (hg.2 t ht)⟩
  ext i
  fin_cases i <;> simp [hg.1,diagonalState]

theorem unshrink (hε : 0 < ε) (hE : 0 < E) (h : |ε/E*x| ≤ ε) : |x| ≤ E := by
  rw [abs_mul,abs_of_pos (div_pos hε hE)] at h
  apply le_of_mul_le_mul_left _ (div_pos hε hE)
  rw [div_mul_cancel₀ _ hE.ne']
  exact h

theorem unenlarge (hε : 0 < ε) (hE : 0 < E) (h : |1/(ε/E)*x| ≤ ε) : |x| ≤ ε^2/E := by
  rw [abs_mul,abs_of_pos (show 0 < 1/(ε/E) by positivity),one_div,
    inv_mul_le_iff₀ (div_pos hε hE)] at h
  exact h.trans_eq (by ring)

theorem untrim (m : Model) (hε : 0 < ε) (hE : 0 < E) (v : Fin m.m → Gp)
    (hv : ∀ i j, |diagonalState (trim m (ε/E)) (v i) j - modelStates m i j| ≤ ε) :
    TyWindow m ε E v := by
  have hs := (div_pos hε hE).ne'
  cases m
  case Pa =>
    intro i
    refine ⟨?_,unenlarge hε hE ?_,?_,unenlarge hε hE ?_,?_,unshrink hε hE ?_⟩
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 0
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 1
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 2
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 3
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 4
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 5
  case Me =>
    intro i
    refine ⟨unshrink hε hE ?_,?_,unshrink hε hE ?_,unenlarge hε hE ?_,?_,unshrink hε hE ?_⟩
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 0
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ,hs] using hv i 1
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 2
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 3
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 4
    · simpa [diagonalState,trim,modelStates,modelStatesQ,normalizedStateQ] using hv i 5
  all_goals
    intro i j
    have eq : diagonalState ![1,1,1] (v i) = v i := by
      ext k
      fin_cases k <;> simp [diagonalState]
    simpa only [trim,eq] using hv i j

#print axioms trim_ne
#print axioms Flow.diagonal
#print axioms unshrink
#print axioms unenlarge
#print axioms untrim
end PaperII.LAChart.Triangular
end

/-! Coordinate estimates in a single triangular upper-affine frame.
A perturbation of all six body rates by δ produces at most 1380 δ
of error on [0,4] when the reference rates are bounded by 2. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
namespace PaperII.LAChart.Triangular

variable {g r p q : ℝ → Gp} {R δ : ℝ}

theorem Flow.step (hg : Flow g r) (hp : Flow p q) (j : Fin 6) (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |originalUpperBodyVelocity (g t) (r t) j - originalUpperBodyVelocity (p t) (q t) j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j - p t j| ≤ 4*R := by
  let F := fun t => g t j - p t j
  let v := fun t => originalUpperBodyVelocity (g t) (r t) j -
    originalUpperBodyVelocity (p t) (q t) j
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt F (v t) (Set.Icc (0:ℝ) 4) t :=
    fun t ht => (hasDerivWithinAt_pi.mp (hg.2 t ht) j).sub
      (hasDerivWithinAt_pi.mp (hp.2 t ht) j)
  have hb : ∀ t ∈ Set.Ico (0:ℝ) 4, ‖v t‖ ≤ R :=
    fun t ht => by rw [Real.norm_eq_abs]; exact hv t ⟨ht.1,ht.2.le⟩
  have hz : F 0 = 0 := by simp [F,hg.1,hp.1]
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  rw [hz,sub_zero,Real.norm_eq_abs,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ht.2 hR)

theorem Flow.bound (hg : Flow g r) (j : Fin 6) (hR : 0 ≤ R)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 4, |originalUpperBodyVelocity (g t) (r t) j| ≤ R) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, |g t j| ≤ 4*R := by
  have hz : Flow (fun _ => 0) (fun _ => 0) := by
    refine ⟨rfl,?_⟩
    intro t _
    have he : originalUpperBodyVelocity 0 0 = 0 := by
      ext i
      fin_cases i <;> simp [originalUpperBodyVelocity]
    rw [he]
    exact (hasDerivAt_const t (0:Gp)).hasDerivWithinAt
  have he : originalUpperBodyVelocity 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [originalUpperBodyVelocity]
  simpa only [Pi.zero_apply,sub_zero] using
    hg.step hz j hR (fun t ht => by rw [he,Pi.zero_apply,sub_zero]; exact hv t ht)

theorem add_err {a b u v A B : ℝ} (h : |a-b| ≤ A) (j : |u-v| ≤ B) :
    |(a+u)-(b+v)| ≤ A+B := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h j)

theorem mul_err {a b u v A B : ℝ} (h : |a-b| ≤ A) (k : |b| ≤ B)
    (j : |u-v| ≤ δ) (l : |v| ≤ 2) (h1 : δ ≤ 1) : |a*u-b*v| ≤ A*3+B*δ := by
  have hu : |u| ≤ 3 := by linarith only [j,l,h1,abs_sub_abs_le_abs_sub u v]
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h hu (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul k j (abs_nonneg _) ((abs_nonneg _).trans k))

theorem Flow.compare (hg : Flow g r) (hp : Flow p q) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |r t i-q t i| ≤ δ)
    (k : ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |q t i| ≤ 2) :
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |g t i-p t i| ≤ 1380*δ := by
  have ha := hg.step hp 0 hδ.le (fun t ht => h t ht 0)
  have hd := hg.step hp 3 hδ.le (fun t ht => h t ht 3)
  have hf := hg.step hp 5 hδ.le (fun t ht => h t ht 5)
  have hA := hp.bound 0 (R:=2) (by norm_num) (fun t ht => k t ht 0)
  have hD := hp.bound 3 (R:=2) (by norm_num) (fun t ht => k t ht 3)
  have hB := hp.bound 1 (R:=18) (by norm_num) (by
    intro t ht
    change |q t 1 + p t 0*q t 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (k t ht 1) (mul_le_mul (hA t ht) (k t ht 3)
      (abs_nonneg _) (by norm_num))).trans_eq (by norm_num))
  have hb := hg.step hp 1 (R:=21*δ) (by positivity) (fun t ht =>
    (add_err (h t ht 1) (mul_err (ha t ht) (hA t ht) (h t ht 3) (k t ht 3) h1)).trans_eq
      (by ring))
  have he := hg.step hp 4 (R:=21*δ) (by positivity) (fun t ht =>
    (add_err (h t ht 4) (mul_err (hd t ht) (hD t ht) (h t ht 5) (k t ht 5) h1)).trans_eq
      (by ring))
  have hc := hg.step hp 2 (R:=345*δ) (by positivity) (fun t ht =>
    (add_err (add_err (h t ht 2) (mul_err (ha t ht) (hA t ht) (h t ht 4) (k t ht 4) h1))
      (mul_err (hb t ht) (hB t ht) (h t ht 5) (k t ht 5) h1)).trans_eq (by ring))
  intro t ht i
  fin_cases i
  · exact (ha t ht).trans (by linarith only [hδ])
  · exact (hb t ht).trans (by linarith only [hδ])
  · exact (hc t ht).trans_eq (by ring)
  · exact (hd t ht).trans (by linarith only [hδ])
  · exact (he t ht).trans (by linarith only [hδ])
  · exact (hf t ht).trans (by linarith only [hδ])

#print axioms Flow.step
#print axioms Flow.bound
#print axioms add_err
#print axioms mul_err
#print axioms Flow.compare
end PaperII.LAChart.Triangular
end


/-! II1592–1633. From normalized rates to the actual samples of a
triangular path. The hypotheses here concern the six rates, the
dilation lengths, and bounded right moves. They do not assume a
sampling determinant. The nontriangular error in the coordinate
interchange is outside this result. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (diagonalState diagonalState_inverse_reverse RightMove)
namespace PaperII.LAChart.Triangular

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

theorem flow_sampling (hTable : PaperII.LRChart.CorrectTable) (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (m : Model) (H U V W B E x y z Δ : ℝ) (g r : ℝ → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
      AxisBounds B (m.third H V W) z → Flow g r →
      RateWindow m (P^(k m))⁻¹ E (fun t => diagonalState (inverseAxes x y z) (r t)) →
      Δ*2^7800*B^7000 ≤ m.gain H U V W →
      Minor 11 Δ (pathNodes m g l) ∧
      ∀ p : Tuple (m.m-1), (∀ i, RightMove (P^a) (p i) (pathNodes m g l i)) →
        Alternative 11 P Δ β p := by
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
end PaperII.LAChart.Triangular
end

/-! I1609 and the triangular part of I1633. Each clock s is signed.
Capital letters denote the frozen nonzero rates. In the swapped
field T denotes the frozen Tx rate (1/β). -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (diagonalState)
namespace PaperII.LAChart.Triangular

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
end PaperII.LAChart.Triangular
end

/-! Sufficient scalar conditions for the five normalized rate windows.
The first case does not use a lower bound on α+βγ. For the last two
cases these are only tests of the triangular comparison system. -/
noncomputable section
open PaperII.LRChart
open PaperI PaperI.OriginalNets
open PaperII.LVChart (diagonalState)
namespace PaperII.LAChart.Triangular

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
    RateWindow .Cb ε E (fun t => diagonalState (inverseAxes (s^3*A*D*F) (s^2*D*F) (s*F))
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
end PaperII.LAChart.Triangular
end

/-! I1611–1614 for each retained portion, including the relative path
before the gauge. The reference scales can be replaced by upper bounds
from the same slot, without discarding zero rates. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.LAChart.Triangular (Flow)
open PaperII.DChart (Rel)
namespace PaperII.LYChart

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
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

def Sampling (k : Model → ℕ) (a n : ℕ) : Prop :=
  ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
  ∀ (m : Model) (h₁ u₁ v₁ w₁ B E x y z Δ : ℝ),
    0 < h₁ → 0 < u₁ → 0 < v₁ → 0 < w₁ → 1 ≤ B → 0 < E →
    AxisBounds B (m.first h₁ u₁ w₁) x → AxisBounds B (m.middle h₁ u₁ w₁) y →
    AxisBounds B (m.third h₁ v₁ w₁) z → Δ*2^7800*B^7000 ≤ m.gain h₁ u₁ v₁ w₁ →
    ∀ {H U V W K : ℝ} {J : CoefficientSpace 11} {p : Gp} {f : ℝ → Gp}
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
    ∃ h : Tuple (m.m-1), PaperI.OriginalNets.Window K J h ∧ Alternative 11 P Δ β h ∧ h 0 = 0 ∧
      ∀ j : Fin (m.m-1), Inside H U V W (R^10) (h j.succ) ∧
        |h j.succ i - q*((j.val:ℝ)+1)| ≤ 1/2

end PaperII.LYChart
end


/-! Uniform absolute boxes for f(s t). The right shear affects only
the a entry. An initial e or d value is allowed to differ from zero. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {H U V W R : ℝ}

theorem absolute_box {g l : Gp} {t : ℝ}
    (hR : 8 ≤ R) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hl : ‖l‖ ≤ R) (ht : |t| ≤ R) (hg : Inside H U V W (512*R) g) :
    Inside H U V W (R^10) (originalUpperAffineComp (originalUpperAffineComp l g)
      (shearFrame (-t))) := by
  let L := 512*R^2
  have hr : 1 ≤ R := by linarith
  have hc : 4*L ≤ R^10 := by
    have h8 : 2048 ≤ R^8 :=
      (show (2048:ℝ) ≤ 8^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
    unfold L
    convert mul_le_mul_of_nonneg_right h8 (sq_nonneg R) using 1 <;> ring
  have h512 : 512*R ≤ L := by unfold L; nlinarith
  have hR' : R ≤ L := by linarith
  have hU := zero_lt_one.trans_le hu
  have hV := zero_lt_one.trans_le hv
  have hW := zero_lt_one.trans_le hw
  have hH' := zero_lt_one.trans_le hH
  have hB : 1 ≤ H+U*V := hH.trans (le_add_of_nonneg_right (by positivity))
  have hE : 1 ≤ H+V*W := hH.trans (le_add_of_nonneg_right (by positivity))
  have hec : H+V*W ≤ H*(U+W)+U*V*W := by
    linarith only [mul_le_mul_of_nonneg_left hu hH'.le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ V*W by positivity),mul_pos hH' hW]
  have hC := hE.trans hec
  have lbd (j : Fin 6) : |l j| ≤ R := (norm_le_pi_norm l j).trans hl
  have inc {x M : ℝ} (hm : 1 ≤ M) (hx : |x| ≤ R) : |x| ≤ L*M :=
    hx.trans (hR'.trans (le_mul_of_one_le_right (by unfold L; positivity) hm))
  have add2 {x y M : ℝ} (hm : 1 ≤ M) (hx : |x| ≤ R) (hy : |y| ≤ 512*R*M) :
      |x+y| ≤ 2*L*M := by
    have hmp := zero_lt_one.trans_le hm
    refine (abs_add_le _ _).trans ?_
    linarith only [inc hm hx,hy,mul_le_mul_of_nonneg_right h512 hmp.le]
  have prod {x M N : ℝ} (j : Fin 6) (h : |x| ≤ 512*R*M) (h' : M ≤ N) :
      |l j*x| ≤ L*N := by
    rw [abs_mul]
    exact (mul_le_mul (lbd j) h (abs_nonneg _) (by positivity)).trans
      ((show R*(512*R*M) = L*M by unfold L;ring).le.trans
        (mul_le_mul_of_nonneg_left h' (by unfold L;positivity)))
  have enlarge {M : ℝ} (hm : 1 ≤ M) : 4*L*M ≤ R^10*M :=
    mul_le_mul_of_nonneg_right hc (zero_le_one.trans hm)
  have ade {x y z M : ℝ} (hm : 1 ≤ M) (h : |x+y| ≤ 2*L*M) (h' : |z| ≤ L*M) :
      |x+y+z| ≤ R^10*M :=
    (abs_add_le _ _).trans (by linarith only [h,h',enlarge hm,abs_nonneg z])
  have ade2 {x y M : ℝ} (hm : 1 ≤ M) (h : |x+y| ≤ 2*L*M) :
      |x+y| ≤ R^10*M := by linarith only [h,enlarge hm,abs_nonneg (x+y)]
  have hd : V ≤ H+U*V := by linarith only [hH,mul_le_mul_of_nonneg_right hu hV.le]
  have hf : W ≤ H+V*W := by linarith only [hH,mul_le_mul_of_nonneg_right hv hW.le]
  rw [show originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-t)) =
      move (originalUpperAffineComp l g) (-t) by rfl,move_eq]
  refine ⟨ade hu (add2 hu (lbd 0) hg.a) (inc hu (by rw [abs_neg];exact ht)),
    ade hB (add2 hB (lbd 1) hg.b) (prod 0 hg.d hd),?_,
    ade2 hv (add2 hv (lbd 3) hg.d),ade hE (add2 hE (lbd 4) hg.e) (prod 3 hg.f hf),
    ade2 hw (add2 hw (lbd 5) hg.f)⟩
  change |l 2+g 2+l 0*g 4+l 1*g 5| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [add2 hC (lbd 2) hg.c,prod 0 hg.e hec,prod 1 hg.f (hf.trans hec),enlarge hC]

#print axioms absolute_box
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {ε : ℝ}

theorem near_crossing {p v : ℝ → ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (h0 : p 0 = 0) (hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt p (v t) (Icc (0:ℝ) 4) t)
    (h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-a| ≤ ε/4096 ∧ p t = a := by
  have dx : ∀ u ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun x => p x-x) (v u-1) (Icc (0:ℝ) 4) u :=
    fun u hu => (hd u hu).sub (hasDerivAt_id' u).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0:ℝ) 4, ‖v u-1‖ ≤ ε/16384 :=
    fun u hu => by rw [Real.norm_eq_abs]; exact h u ⟨hu.1,hu.2.le⟩
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |p t-t| ≤ ε/4096 := by
    have he := norm_image_sub_le_of_norm_deriv_le_segment' dx hb t ht
    rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,sub_zero] at he
    linarith only [he,mul_le_mul_of_nonneg_left ht.2 hε.le]
  have ht := (abs_le.mp (hx 4 (by constructor <;> norm_num))).1
  have ha' : a ∈ Icc (p 0) (p 4) := by
    rw [h0]
    exact ⟨ha.1,by linarith only [ha.2,h1,ht]⟩
  obtain ⟨t,hi,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4)
    (f:=p) (fun x h' => (hd x h').continuousWithinAt) ha'
  exact ⟨t,hi,by rw [abs_sub_comm,← he];exact hx t hi,he⟩

theorem node_three (m : Model) (j : Fin m.m) : (j.val:ℝ) ∈ Icc (0:ℝ) 3 := by
  have h : m.m ≤ 4 := by cases m <;> decide
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show j.val ≤ 3 by omega)⟩

#print axioms near_crossing
#print axioms node_three
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart


theorem model_speed (m : Model) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |originalUpperBodyVelocity (path (field m) t) (field m) j| ≤ 162 := by
  have h := constant_flow (field m)
  have low (i : Fin 6) (hi : i = 0 ∨ i = 3) : |path (field m) t i| ≤ 8 := by
    refine (h.bound i (R:=2) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u _
    rcases hi with rfl|rfl
    · exact field_le m 0
    · exact field_le m 3
  have a := low 0 (Or.inl rfl)
  have d := low 3 (Or.inr rfl)
  have b : |path (field m) t 1| ≤ 72 := by
    refine (h.bound 1 (R:=18) (by norm_num) ?_ t ht).trans_eq (by norm_num)
    intro u hu
    have a' := h.bound 0 (R:=2) (by norm_num) (fun _ _ => field_le m 0) u hu
    change |field m 1+path (field m) u 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a' (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  have v (i : Fin 6) : |field m i| ≤ 162 := (field_le m i).trans (by norm_num)
  fin_cases j
  · exact v 0
  · change |field m 1+path (field m) t 0*field m 3| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 1) (mul_le_mul a (field_le m 3)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · change |field m 2+path (field m) t 0*field m 4+path (field m) t 1*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (add_le_add (field_le m 2) (mul_le_mul a (field_le m 4)
      (abs_nonneg _) (by norm_num))) (mul_le_mul b (field_le m 5)
        (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  · exact v 3
  · change |field m 4+path (field m) t 3*field m 5| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (field_le m 4) (mul_le_mul d (field_le m 5)
      (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · exact v 5

theorem model_deviation (m : Model) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 4)
    (hu : u ∈ Icc (0:ℝ) 4) (j : Fin 6) :
    |path (field m) t j-path (field m) u j| ≤ 162*|t-u| := by
  have hd : ∀ x ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt (fun y => path (field m) y j)
        (originalUpperBodyVelocity (path (field m) x) (field m) j) (Icc (0:ℝ) 4) x :=
    fun x hx => hasDerivWithinAt_pi.mp ((constant_flow (field m)).2 x hx) j
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C:=162)
    (fun x hx => by rw [Real.norm_eq_abs]; exact model_speed m x hx j)
    (convex_Icc _ _) hu ht
  simpa only [Real.norm_eq_abs] using h

#print axioms model_speed
#print axioms model_deviation
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {w ε δ d f a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem mixed_speed {D X y : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hfc : |a| ≤ 1/2) (hf : |f| ≤ 1/4)
    (hy : Rel δ y f) (h1 : δ ≤ 1)
    (hD : |D| ≤ 8*X) (hs : X*|f| ≤ ε/2^24) (he : δ ≤ ε/2^24) :
    |(1+D*y+a*y)/(1+a*f)-1| ≤ ε/16384 := by
  have hLo : 1/2 ≤ 1+a*f := by
    have u := (neg_le_abs (a*f)).trans (by
      rw [abs_mul]
      exact mul_le_mul hfc hf (abs_nonneg _) (by norm_num) : |a*f| ≤ 1/2*(1/4))
    linarith
  have hL : 0 < 1+a*f := by linarith
  have hA : |a*(y-f)| ≤ ε/2^24 := by
    rw [abs_mul]
    have h := mul_le_mul hfc (show |y-f| ≤ δ*|f| from hy) (abs_nonneg _) (by norm_num)
    linarith only [h,hδ,he,mul_le_mul_of_nonneg_left hf hδ]
  have hX : 0 ≤ 8*X := (abs_nonneg _).trans hD
  have hB : |D*y| ≤ 16*(ε/2^24) := by
    rw [abs_mul]
    exact (mul_le_mul hD (hy.bound h1) (abs_nonneg _) hX).trans (by linarith only [hs])
  rw [show (1+D*y+a*y)/(1+a*f)-1 = (D*y+a*(y-f))/(1+a*f) by field_simp;ring,
    abs_div,abs_of_pos hL,div_le_iff₀ hL]
  refine (abs_add_le _ _).trans ?_
  linarith only [hA,hB,hε,mul_le_mul_of_nonneg_left hLo hε.le]

theorem e_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2) (hf : |p 5| ≤ 1/4)
    (hs : |w| * |p 3| * |p 5| ≤ ε/2^24) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧
      g t 4 + a*g t 5 = w*(1+a*p 5)*c := by
  have hL : 0 < 1+a*p 5 := by
    have h := neg_le_abs (a*p 5)
    rw [abs_mul] at h
    linarith only [h,mul_le_mul ha hf (abs_nonneg _) (by norm_num)]
  let ψ := fun t => (g t 4+a*g t 5)/(w*(1+a*p 5))
  let v := fun t => (1+g t 3*r t 5+a*r t 5)/(1+a*p 5)
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((h 4).add ((h 5).const_mul a)).div_const (w*(1+a*p 5)) using 1
    change (1+g t 3*r t 5+a*r t 5)/(1+a*p 5) =
      (w+g t 3*(w*r t 5)+a*(w*r t 5))/(w*(1+a*p 5))
    field_simp
    ring
  have hδ1 : δ ≤ 1 := by linarith only [he,h1]
  have hD := hg.bound 3 (R:=|w| *(2*|p 3|)) (by positivity)
    (fun t ht => by
      change |w*r t 3| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr t ht 3).bound hδ1) (abs_nonneg _))
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    exact mixed_speed hε hδ ha hf (hr t ht 5) hδ1 ((hD t ht).trans_eq (by ring)) hs he
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hL.ne')).mp he').trans (mul_comm _ _)⟩

#print axioms mixed_speed
#print axioms e_step
end PaperII.LYChart
end

noncomputable section
open PaperII.LRChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

open PaperII.LRChart (signedNodes asTuple)
open PaperII.LVChart (diagonalState_inverse_reverse)

def TimeGrid (ε : ℝ) (T : ℕ → ℝ) :=
  T 0 = 0 ∧ ∀ j, j ≤ 3 → T j ∈ Icc (0:ℝ) 4 ∧ |T j - j| ≤ ε/4096

theorem shifted_window {g r : ℝ → Gp} {ε E : ℝ} {T : ℕ → ℝ} (m : Model)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    (hg : Flow g r) (hr : RateWindow m ε E r) (hT : TimeGrid ε T) :
    PaperII.LAChart.TyWindow m ε E (fun i => g (T i.val)) := by
  have hf := hg.diagonal _ (trim_ne m (div_pos hε hE))
  have hs := hf.compare (constant_flow (field m)) (δ:=ε/2048) (by positivity)
    (by linarith only [h1]) hr (fun _ _ => field_le m)
  apply untrim m hε hE
  intro i j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨ht,hδ⟩ := hT.2 i.val (by omega)
  have h := hs _ ht j
  have hu := model_deviation m ht (node m i) j
  rw [samples] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add h hu).trans
    (by linarith only [hδ,hε]))

theorem normalized_nodes (m : Model) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (g : ℝ → Gp) (T : ℕ → ℝ) (l : Gp) :
    signedNodes m x y z (fun i => diagonalState (inverseAxes x y z) (g (T i.val))) l =
      fun i => originalUpperAffineComp l (g (T i.val)) := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  funext i
  exact congrArg (originalUpperAffineComp l) (diagonalState_inverse_reverse _ hs (g (T i.val)))

#print axioms shifted_window
#print axioms normalized_nodes
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {w ε δ a q : ℝ} {g r : ℝ → Gp} {p : Gp} {i : Fin 6}

theorem d_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j)) (hp : p 3 ≠ 0)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧ g t 3 = w*p 3*c := by
  let ψ := fun t => g t 3/(w*p 3)
  let v := fun t => r t 3/p 3
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    convert (hasDerivWithinAt_pi.mp (hg.2 t ht) 3).div_const (w*p 3) using 1
    change r t 3/p 3 = w*r t 3/(w*p 3)
    field_simp
    ring
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    unfold v
    rw [div_sub_one hp,abs_div,div_le_iff₀ (abs_pos.mpr hp)]
    exact (show |r t 3-p 3| ≤ δ*|p 3| from hr t ht 3).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hε,he]) (abs_nonneg _))
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hp)).mp he').trans (mul_comm _ _)⟩

def offset (g : ℝ → Gp) (a t : ℝ) (i : Fin 6) :=
  if i = 4 then g t 4 + a*g t 5 else g t 3

theorem choose_times (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2)
    (hc : (i = 4 ∧ q = w*(1+a*p 5) ∧ |p 5| ≤ 1/4 ∧ |w| * |p 3| * |p 5| ≤ ε/2^24) ∨
          (i = 3 ∧ q = w*p 3 ∧ p 3 ≠ 0)) :
    ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ j : ℕ, j ≤ 3 → offset g a (T j) i = q*j := by
  have pick (j : ℕ) : ∃ t : ℝ, (j = 0 → t = 0) ∧ (j ≤ 3 → t ∈ Icc (0:ℝ) 4 ∧
      |t-j| ≤ ε/4096 ∧ offset g a t i = q*j) := by
    by_cases hz : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp [offset,hg.1]
      positivity
    by_cases hj : j ≤ 3
    · have h : (j:ℝ) ∈ Icc (0:ℝ) 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
      rcases hc with ⟨rfl,rfl,hf,hs⟩|⟨rfl,rfl,hp⟩
      · obtain ⟨t,ht,hn,hq⟩ := e_step hw hε h1 hδ he hg hr ha hf hs h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
      · obtain ⟨t,ht,hn,hq⟩ := d_step hw hε h1 he hg hr hp h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
    · exact ⟨0,fun _ => rfl,fun h => (hj h).elim⟩
  choose T h0 h using pick
  exact ⟨T,⟨h0 0 rfl,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩⟩,fun j hj => (h j hj).2.2⟩

#print axioms d_step
#print axioms choose_times
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart


def picked (m : Model) (f : ℝ → Gp) (s : ℝ) (T : ℕ → ℝ) : Tuple (m.m-1) :=
  Fin.cases 0 (fun j => f (s*T (j.val+1)))

theorem picked_window (m : Model) {K H s σ ε : ℝ} {f : ℝ → Gp} {J : CoefficientSpace 11}
    {T : ℕ → ℝ} (hf : YTrace K H J σ f) (hs : 0 < s) (h4 : s*4 ≤ H/2) (hT : TimeGrid ε T) :
    PaperI.OriginalNets.Window K J (picked m f s T) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback J 0 α| ≤ 2*K
    rw [PaperII.LVChart.at_zero]
    exact hf.fixed
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  have h := (hT.2 (j.val+1) (by omega)).1
  exact hf.window _ ⟨mul_nonneg hs.le h.1,(mul_le_mul_of_nonneg_left h.2 hs.le).trans h4⟩

theorem picked_moves (m : Model) {s R B ε : ℝ} {f g : ℝ → Gp} {l : Gp} {T : ℕ → ℝ}
    (hT : TimeGrid ε T) (h0 : g 0 = 0) (hR : R ≤ B) (hl : ‖l‖ ≤ R)
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∃ u : Gp, ‖u‖ ≤ R ∧
      f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u) :
    ∀ i, RightMove B (picked m f s T i) (originalUpperAffineComp l (g (T i.val))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · refine Or.inr ⟨l,?_,hl.trans hR⟩
    change originalUpperAffineComp l (g (T 0)) = originalUpperAffineComp 0 l
    rw [hT.1,h0]
    funext j
    fin_cases j <;> simp [originalUpperAffineComp]
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨u,hu,he⟩ := hr _ (hT.2 (j.val+1) (by omega)).1
  exact Or.inl ⟨u,he,hu.trans hR⟩

#print axioms picked_window
#print axioms picked_moves
end PaperII.LYChart
end

/-! Offsets in absolute output coordinates. The initial d value
contributes a drift to e and is included in the normalization. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

theorem origin_offset {z l x : Gp} {g : ℝ → Gp} {t τ u : ℝ} {i : Fin 6}
    (hl : l = move z τ)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l (g t)) (shearFrame (-u)))
    (hi : i = 4 ∨ i = 3) :
    x i = z i + offset g (z 3) t i := by
  rw [hx,hl,move_eq]
  rcases hi with rfl|rfl <;> simp [offset,originalUpperAffineComp,shearFrame]
  ring

theorem Portion.anchored {p : Gp} {f : ℝ → Gp} {s w B ε H U V W : ℝ}
    (hp : Portion p f s w B ε)
    (hB : 8 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hε : ε ≤ 1) (hω : |w| ≤ H)
    (h₀ : H*|p 0| ≤ U) (h₁ : |p 1| ≤ B) (h₃ : H*|p 3| ≤ V) (h₅ : H*|p 5| ≤ W) :
    ∃ (g r : ℝ → Gp) (l : Gp), ‖l‖ ≤ B ∧
      Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)) ∧
      ∀ t ∈ Icc (0:ℝ) 4,
        (∀ i, Rel ε (r t i) (p i)) ∧
        Inside H U V W (B^10) (f (s*t)) ∧
        (∀ i, i = 4 ∨ i = 3 → f (s*t) i = f 0 i + offset g (f 0 3) t i) ∧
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
  have hbox := physical_box hz hsys (by linarith : 1 ≤ B) hH hu hv hw hω (by
    intro t ht
    have h := hbound t ht
    refine ⟨(h 0).trans (by linarith only [h₀]),(h 1).trans ?_,
      (h 3).trans (by linarith only [h₃]),(h 5).trans (by linarith only [h₅])⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by positivity)])
  refine ⟨g,r,l,hl,⟨hz,hsys⟩,?_⟩
  intro t ht
  obtain ⟨_,_,_,hr,hτ,hs,hf⟩ := hg t ht
  exact ⟨hr,hf.symm ▸ absolute_box hB hH hu hv hw hl hτ (hbox t ht),
    fun _ hi => origin_offset hl' hf hi,shearFrame (-τ t),hs,hf⟩

#print axioms origin_offset
#print axioms Portion.anchored
end PaperII.LYChart
end
