import VSection
import RQMarginCore
import RQCompare
import RQATransport

/-! Simultaneous sampled-minor and Gram transfer for all six models.
The hypothesis on the normalized states is explicitly coordinatewise.
For Pa the separate f coordinates can be large, and for Me the
separate a, c and f coordinates can be large. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.VChart (RightMove moved_gram)
namespace PaperII.RAChart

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

theorem stable_sampling (hTable : PaperII.RChart.CorrectTable) (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (c : Model) (H U V W B E x y z Δ : ℝ) (h : Fin c.m → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (c.first H U W) x → AxisBounds B (c.middle H U W) y →
      AxisBounds B (c.third H V W) z → TyWindow c (P^(k c))⁻¹ E h →
      Δ*2^90*B^370 ≤ c.gain H U V W →
      Minor 5 Δ (signedNodes c x y z h l) ∧
      ∀ p : Tuple (c.m-1), (∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)) →
        Alternative 5 P Δ β p := by
  obtain ⟨k,hk⟩ := stable_windows hTable
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨k,n,?_⟩
  intro P β hP hβ c H U V W B E x y z Δ h l hH hU hV hW hB hE hx hy hz hw hΔ
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold c hH hU hV hW hB hx hy hz hΔ
  have hm := signed_minor c hx' hy' hz' h l (hk c P hP E hE h hw) hg
  exact ⟨hm, fun p hp => Or.inr ⟨_,hm,hn P β hP hβ p _ hp⟩⟩

#print axioms stable_windows
#print axioms stable_sampling
end PaperII.RAChart
end

/-! The constant-rate triangular paths behind the six normalized tests.
The six entries are ordered A, C, Tx, D, Ty, Tz. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart.Triangular

def field : Model → Gp
  | .Mf => ![1,0,0,0,0,1]
  | .Pf => ![0,1,0,0,0,1]
  | .Pa => ![2,0,0,0,1,0]
  | .Me => ![0,1,0,0,1,0]
  | .Le => ![1,0,0,1,1,0]
  | .Md => ![0,0,1,1,0,1]
  | .Cf | .Ce | .Cd => ![1,0,0,1,0,1]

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
end PaperII.RAChart.Triangular
end

/-! Trim only coordinates which are allowed to vary independently.
The two extra dilations have determinant character one. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.VChart (diagonalState diagonal_deriv)
namespace PaperII.RAChart.Triangular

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
end PaperII.RAChart.Triangular
end

/-! Coordinate estimates in a single triangular upper-affine frame.
A perturbation of all six body rates by δ produces at most 1380 δ
of error on [0,4] when the reference rates are bounded by 2. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
namespace PaperII.RAChart.Triangular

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
end PaperII.RAChart.Triangular
end
