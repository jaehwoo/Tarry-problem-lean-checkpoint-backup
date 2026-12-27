import SXVBandSum
import SXVNormalize
import SXVFrameCore
import SXVFlow

/-! At a long level only the geometric realization of the samples is
needed. Neither a volume estimate nor a minor lower bound is a hypothesis. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.SexticD
namespace PaperII.SVChart

structure Choice where
  row : Row
  u : ℝ
  w : ℝ
  q : Fin (row.cert.m - 1) → ℝ

def Choice.V (d : Choice) := d.row.band d.u d.w
def Choice.W (d : Choice) := max 1 d.w
def Choice.key (d : Choice) := bandKey d.row d.V d.W

def Gram {r : ℕ} (P β : ℝ) (h g : Tuple r) : Prop :=
  ∀ F : CoefficientSpace 6,
    P ^ (-β) * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 6 (r+1) g F)^2 ≤
      coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 6 (r+1) h F)^2 ∧
    coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 6 (r+1) h F)^2 ≤
      P^β * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 6 (r+1) g F)^2

def Sampled (d : Choice) (K f b : ℕ) (A t β P H : ℝ) (Z : CoefficientSpace 6) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i, Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    (h = asTuple d.row.cert p ∨ Gram P β h (asTuple d.row.cert p))

def SamplingCover (K f b e : ℕ) (A t β P Q H : ℝ) (U : Set (CoefficientSpace 6)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, Sampled (d i) K f b A t β P H Z

theorem sampling_to_sheets {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 6)}
    (st : Stable K) (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A)
    (he : 378*A + K ≤ (e:ℝ)) (hH : 0 < H)
    (hc : SamplingCover K f b e A t β P Q H U) :
    LongSheet f b e t β P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin n → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨n,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,h,p,hwin,h0,hfit,hp,heq⟩ := hcov Z hZ
    refine ⟨i,h,hwin,h0,hfit,?_⟩
    have hmin := normal_minor st _ hP hQ hA he hH (hv i) (hw' i) hp
    change OriginalNets.Alternative 6 P _ β h
    rcases heq with rfl|hg
    · exact Or.inl hmin
    · exact Or.inr ⟨_,hmin,hg⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

#print axioms sampling_to_sheets
end PaperII.SVChart
end

/-! II1339–1360. The identity block belongs to the original coefficient
window. The minor is taken on a separate tuple, whose initial block may
be polynomially large. No estimate on a minor is assumed here. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.SVChart

theorem gram_at_identity (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {r : ℕ} (h p : Tuple r), h 0 = 0 → ‖p 0‖ ≤ P^a →
      (∀ i : Fin r, RightMove (P^a) (h i.succ) (p i.succ)) → Gram P β h p := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ r h p hzero hp hm
  apply hn P β hP hβ h p
  intro i
  refine Fin.cases ?_ hm i
  exact Or.inr ⟨p 0,by rw [hzero,zero_comp],hp⟩

def FrameWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 6) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)

theorem sampled_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b : ℕ} {A t β P H : ℝ} {Z : CoefficientSpace 6} {d : Choice},
      2 ≤ P → (n:ℝ) ≤ β → FrameWitness d K f b a A P H Z →
      Sampled d K f b A t β P H Z := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b A t β P H Z d hP hβ ⟨h,p,hwin,hzero,hfit,hmin,hp,hm⟩
  refine ⟨h,p,hwin,?_,hfit,hmin,Or.inr (hn P β hP hβ h _ hzero hp hm)⟩
  rw [hzero,norm_zero]
  exact Real.rpow_nonneg (by linarith) _

def frameNodes {m : ℕ} (j : Gp) (x u : ℝ → Gp) (times : Fin m → ℝ) : Tuple m :=
  Fin.cases 0 (fun i => originalUpperRelativeFrame j (originalUpperAffineComp (x (times i)) (u (times i))))

theorem frames_of_section {d : Choice} {K f b a : ℕ} {A P H : ℝ} {Z : CoefficientSpace 6}
    (j : Gp) (x u : ℝ → Gp) {span speed err spacing σ : ℝ} (hs : σ*σ = 1)
    (hspan : 0 < span) (hspeed : 0 < speed) (herr : 0 ≤ err) (hspacing : err < spacing)
    (hroom : ((d.row.cert.m - 1 : ℕ):ℝ)*spacing + err ≤ speed*span)
    (hu : ∀ t ∈ Set.Icc 0 span, u t 3 = 0)
    (hq : ContinuousOn (fun t => σ*(x t 3 - j 3)) (Set.Icc 0 span))
    (hstart : |σ*(x 0 3 - j 3)| ≤ err)
    (hslope : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 span → t ∈ Set.Icc 0 span → s ≤ t →
      speed*(t-s) ≤ σ*(x t 3 - j 3) - σ*(x s 3 - j 3))
    (hlevels : ∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing)
    (hpath : ∀ times : Fin (d.row.cert.m - 1) → ℝ, StrictMono times →
      (∀ i, 0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i) →
      let h := frameNodes j x u times
      ∃ p : Fin d.row.cert.m → Gp,
        Window (P^f) Z h ∧
        (∀ i : Fin (d.row.cert.m - 1), Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ)) ∧
        Normal d.row K P A H d.V d.W p ∧
        ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
        ∀ i : Fin (d.row.cert.m - 1),
          RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)) :
    FrameWitness d K f b a A P H Z := by
  obtain ⟨times,hmono,he⟩ := section_levels (d.row.cert.m - 1) j x u hs hspan hspeed
    herr hspacing hroom hu hq hstart hslope
  have htimes (i : Fin (d.row.cert.m - 1)) :
      0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i := by
    refine ⟨(he i).1,(he i).2.1,?_⟩
    rw [hlevels]
    exact (he i).2.2
  obtain ⟨p,hw,hf,hp,hzero,hm⟩ := hpath times hmono htimes
  exact ⟨frameNodes j x u times,p,hw,rfl,fun i => ⟨hf i,(htimes i).2.2⟩,hp,hzero,hm⟩

def FrameCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 6)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, FrameWitness (d i) K f b a A P H Z

theorem cover_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 6)},
      2 ≤ P → (n:ℝ) ≤ β → FrameCover K f b e a A P Q H U →
      SamplingCover K f b e A t β P Q H U := by
  obtain ⟨n,hn⟩ := sampled_of_frames a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U hP hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  refine ⟨k,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,hi⟩ := hcov Z hZ
  exact ⟨i,hn hP hβ hi⟩

#print axioms cover_of_frames
#print axioms gram_at_identity
#print axioms sampled_of_frames
#print axioms frames_of_section
end PaperII.SVChart
end

/-! I1454–1460, II1339–1360. The normalized model lives in the moving
frame at the corrected anchor. Restore the same left factor at every
sample before comparing the right factors at the individual samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.SVChart

def shiftedTuple (c : Cert) (l : Gp) (p : Fin c.m → Gp) : Tuple (c.m - 1) :=
  fun i => originalUpperAffineComp l (asTuple c p i)

/-- P4 has zero x weight. Only its y,z action is relevant. -/
def Compatible (c : Cert) (p q : Fin c.m → Gp) : Prop :=
  p = q ∨ (c = .P4 ∧ ∀ i, p i 3 = q i 3 ∧ p i 4 = q i 4 ∧ p i 5 = q i 5)

def LeftWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 6) : Prop :=
  ∃ (l : Gp) (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    (∃ p₀, Normal d.row K P A H d.V d.W p₀ ∧ Compatible d.row.cert p p₀) ∧
    ‖shiftedTuple d.row.cert l p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (shiftedTuple d.row.cert l p i.succ)

def LeftCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 6)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, LeftWitness (d i) K f b a A P H Z


theorem shiftedTuple_zero (c : Cert) (p : Fin c.m → Gp) :
    shiftedTuple c 0 p = asTuple c p := by
  funext i
  exact zero_comp _

#print axioms shiftedTuple_zero
end PaperII.SVChart
end

/-! The zero x weight of the terminal minor permits projection before
comparison. Only the two L certificates can forget independent translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

def active (c : Cert) (z : Gp) : Gp :=
  if c = .P4 then ![0,0,0,z 3,z 4,z 5] else z

def coarse (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

def scaled (r : Row) (H V W : ℝ) (s : Fin 3 → ℝ) (z : Gp) : Gp :=
  diagonalState (fun i => (s i)⁻¹)
    (diagonalState (fun i => (coarse r H V W i)⁻¹) (active r.cert z))

theorem coarse_ne (r : Row) {H V W : ℝ} (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) :
    ∀ i, coarse r H V W i ≠ 0 := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos hH hV hW
  intro i
  fin_cases i
  · exact hx.ne'
  · exact hy.ne'
  · exact hz.ne'

theorem active_deriv (c : Cert) {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => active c (x y))
      (originalUpperBodyVelocity (active c (x t)) (active c v)) I t := by
  by_cases hc : c = .P4
  · apply hasDerivWithinAt_pi.mpr
    intro j
    fin_cases j
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 3
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 4
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 5
  · simpa [active,hc] using hx

theorem diagonal_deriv (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => diagonalState s (x y))
      (originalUpperBodyVelocity (diagonalState s (x t)) (diagonalState s v)) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hd := hasDerivWithinAt_pi.mp hx j
  fin_cases j
  · exact hd.const_mul (s 0 / s 1)
  · convert hd.const_mul (s 0 / s 2) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · convert hd.const_mul (s 0) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 1 / s 2)
  · convert hd.const_mul (s 1) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 2)

open scoped Classical in
def completeNodes (c : Cert) (z : Fin c.m → Gp) (i : Fin c.m) (j : Fin 6) : ℝ :=
  if keep c j then z i j else modelStates c i j

theorem fill_linear (c : Cert) (a b : Fin 3 → ℝ) (z : Fin c.m → Gp) :
    LinearAgreement c (fun i => diagonalState a (diagonalState b (z i)))
      (fun i => diagonalState a (diagonalState b (completeNodes c z i))) := by
  by_cases hc : c = .L4 ∨ c = .L5
  · refine Or.inr ⟨hc,fun i => ?_⟩
    simp [diagonalState,completeNodes,keep]
  · have he : completeNodes c z = z := by
      funext i j
      exact if_pos (show keep c j from Or.inr (Or.inr (Or.inr (not_or.mp hc))))
    rw [he]
    exact Or.inl rfl

#print axioms coarse_ne
#print axioms active_deriv
#print axioms diagonal_deriv
#print axioms fill_linear
end PaperII.SVChart
end

/-! II1339–1360. A body-rate estimate on the common short interval implies
the certificate-specific determinant comparison in the physical frame. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

def RateClose (r : Row) (K : ℕ) (P A H V W : ℝ) (v : ℝ → Gp) : Prop :=
  ∃ (s : Fin 3 → ℝ) (ε : ℝ), (∀ i, TwoSidedPowerBound P A (s i)) ∧
    0 ≤ ε ∧ ε ≤ 1 ∧ 2000*ε ≤ P^(-(K:ℝ)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep r.cert j →
      |scaled r H V W s (v t) j - rates r.cert j| ≤ ε

theorem rate_nodes {r : Row} {K : ℕ} {P A H V W : ℝ} {v x : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (hx : x 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (h : RateClose r K P A H V W v) :
    ∃ p, Normal r K P A H V W p ∧ Compatible r.cert (fun i => x i.val) p := by
  obtain ⟨s,ε,hs,he,he1,heK,hr⟩ := h
  have hc := coarse_ne r hH hV hW
  have hs' : ∀ i, s i ≠ 0 := fun i => (hs i).1
  let g := fun t => scaled r H V W s (x t)
  have h0 : g 0 = 0 := by
    funext j
    by_cases hq : r.cert = .P4 <;> fin_cases j <;>
      simp [g,scaled,diagonalState,active,hq,hx]
  have hf := flow_nodes r.cert g (fun t => scaled r H V W s (v t)) he he1 h0
    (fun t ht => diagonal_deriv _ (fun i => inv_ne_zero (hs' i))
      (diagonal_deriv _ (fun i => inv_ne_zero (hc i)) (active_deriv _ (hd t ht)))) hr
  let z : Fin r.cert.m → Gp := fun i => g i.val
  refine ⟨fun i => active r.cert (x i.val),⟨s,completeNodes r.cert z,hs,?_,?_⟩,?_⟩
  · intro i j
    by_cases hj : keep r.cert j
    · simpa only [completeNodes,if_pos hj,z] using (hf i j hj).trans heK
    · simp only [completeNodes,if_neg hj,sub_self,abs_zero]
      exact (mul_nonneg (by norm_num) he).trans heK
  · have ha := fill_linear r.cert (coarse r H V W) s z
    simp only [z,g,scaled,diagonalState_inverse_reverse s hs',
      diagonalState_inverse_reverse _ hc] at ha
    exact ha
  · by_cases hp : r.cert = .P4
    · refine Or.inr ⟨hp,fun i => ?_⟩
      simp [active,hp]
    · exact Or.inl (by funext i; simp [active,hp])

#print axioms rate_nodes
end PaperII.SVChart
end
