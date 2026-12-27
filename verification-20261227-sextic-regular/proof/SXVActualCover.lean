import SXVBranch
import SXVThreshold
import SXVSignificant
import SXVReady
import SXVShearStop

/-! Select a common spacing by row. The input at the corrected anchor
has no estimates on the normalized path away from that point. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.SVChart

def diagPower (n : ℕ) : ℝ := ((26*n:ℕ):ℝ) + ((26*n:ℕ):ℝ) + ((26*n:ℕ):ℝ)

theorem small_error {P B : ℝ} {K n : ℕ} (hP : 2 ≤ P) (hp : B = P^n) (hn : K+13 ≤ n) :
    0 ≤ B⁻¹ ∧ 3*B⁻¹ ≤ 1 ∧ 6000*B⁻¹ ≤ P^(-(K:ℝ)) := by
  have h : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  have h1 : (6000:ℝ) ≤ P^13 :=
    (by norm_num : (6000:ℝ) ≤ 2^13).trans (pow_le_pow_left₀ (by norm_num) hP _)
  have h2 : 6000*P^K ≤ B := calc
    _ ≤ P^13*P^K := by gcongr
    _ = P^(K+13) := by rw [pow_add,mul_comm]
    _ ≤ B := hp.symm ▸ pow_le_pow_right₀ h hn
  have h3 : 6000 ≤ B := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h : 1 ≤ P^K)).trans h2
  have h4 : 0 < B := by linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ h4]
    linarith
  · rw [Real.rpow_neg h0.le,Real.rpow_natCast,← div_eq_mul_inv,← one_div,div_le_div_iff₀ h4 (by positivity)]
    simpa using h2

theorem ready_anchor {P B H σ u w : ℝ} {K n : ℕ} {a : Gp} {v : Fin 3 → ℝ} {r : Row}
    (hP : 2 ≤ P) (hp : B = P^n) (hn : K+13 ≤ n) (hr : Ready P B H σ n a v r u w) :
    AnchorComparison r K (n*24) P (diagPower n) H u w (σ*stepSize B H r) B⁻¹ a v := by
  obtain ⟨_,_,_,_,hreg,hbox,hg,hsize,hres⟩ := hr
  have he := small_error hP hp hn
  have eq : P^(n*24) = B^24 := by rw [pow_mul,hp]
  exact ⟨eq.symm ▸ hbox,eq.symm ▸ hg,⟨_,reference_size hP (by positivity) hreg hsize,
    residual_close he.1 hres⟩,he⟩

variable {R M U P B σ : ℝ} {b : Five 6} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 6} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem OnJetSlot.short_rates (hslot : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 3)
    (hr : 1 ≤ r) (hs : σ*σ = 1) (hP : 2 ≤ P) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hready : let A := F.A l.1
              let j := l.2.1.1
              let h := l.2.1.2.1
              ∃ ρ u w, Ready P B ((2:ℝ)^e) σ n (slotRate A j h x (ψ 0))
                (extrasAt A j h x (ψ 0)) ρ u w) :
    ShortRates k (n*24) (diagPower n) P ((2:ℝ)^e) (stepSize B ((2:ℝ)^e)) f := by
  obtain ⟨ρ,u,w,hready⟩ := hready
  have href := ready_anchor hP hpow hn hready
  obtain ⟨hu,hw,h₁,h₂,hreg,_⟩ := hready
  let δ := stepSize B ((2:ℝ)^e) ρ
  have hd : 0 < δ := (spacing_bounds hB hH ρ).1
  obtain ⟨hlen,he⟩ := short_enough hB hH hs hU ρ
  obtain ⟨t,d,y,p,q,_,hc,hj,_,_,hv⟩ := hslot.velocity hb hd hlen
  have eq : P^(n*24) = B^24 := by rw [pow_mul,hpow]
  rw [← eq] at h₁ h₂ hreg
  refine ⟨ρ,u,w,hd,hlen,hu,hw,h₁,h₂,hreg,?_⟩
  let A := F.A l.1
  let j := l.2.1.1
  let i := l.2.1.2.1
  let a := fun s => slotRate A j i x (ψ (δ*s))
  let v := fun s => extrasAt A j i x (ψ (δ*s))
  have hh : AnchorComparison ρ k (n*24) P (diagPower n) ((2:ℝ)^e) u w (σ*δ) B⁻¹ (a 0) (v 0) := by
    simpa only [a,v,mul_zero] using href
  apply transfer_rates (p:=fun s => ratePrime A j i x (ψ (δ*s))) hP (by positivity) hreg hh
  · exact hv.body
  · exact fun s h i => hv.observed_step s h (.inl i) 0
  · intro s h i'
    simp only [a,mul_zero]
    exact hj.rate_rel hv hr he s h i'
  · intro s h i'
    simp only [v,mul_zero]
    exact hj.mixed_rel hv hr he s h i'
  · intro s h
    have hz := hc.2.2.2.2.1.normalized _ (hv.member s h)
    rw [hb] at hz
    exact mixed_at A j i x hz ρ (σ*δ)

#print axioms small_error
#print axioms ready_anchor
#print axioms OnJetSlot.short_rates
end PaperII.SVChart
end

/-! II1339–1360. Every actual allocation on a long d branch supplies
the same reference level grid per row. No partition of the coefficient
event by a new choice of labels is made. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.SVChart

variable {R M U P B σ : ℝ} {b : Five 6} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 6} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ}

def LongPoints (R U B : ℝ) (r e : ℕ) : Prop :=
  ∀ {M : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    (A : Sheet b R M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (t : Fin ((A.T j h).n+1)) (x : Base 6) (I : Set ℝ),
    b.1.index = 3 → AllJets A j h x r U e I → SlotEstimate A j h t x r U e I →
    ∀ y ∈ I, StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y)

theorem OnJetSlot.from_stop (hslot : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 3)
    (hr : 1 ≤ r) (hs : σ*σ = 1) (hP : 2 ≤ P) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hst : LongPoints R U B r e) :
    ShortRates k (n*24) (diagPower n) P ((2:ℝ)^e) (stepSize B ((2:ℝ)^e)) f := by
  apply hslot.short_rates hb hr hs hP hpow hB hU hH hn
  obtain ⟨t,d,_,y,p,q,_,_,_,hc,hj,_,_,hψ,_⟩ := hslot
  have hy : ψ 0 ∈ Icc (min p q) (max p q) := by rw [hψ]; exact hc.2.2.1
  have hp := hst _ _ _ t _ _ hb hj hc.2.2.2.2.1 _ hy
  have hU' := (le_abs_self _).trans hU
  obtain ⟨ρ,u,w,hready,_⟩ := choose_ready hP hB hpow hH hs hp
    (hj.rate_span hU' _ hy 0) (hj.rate_span hU' _ hy 5)
    (hj.mixed_span hU' _ hy 0) (hj.mixed_span hU' _ hy 1)
  exact ⟨ρ,u,w,hready⟩

theorem section_cover (samples : ℕ) {κ ρ : Type} {Q L : ℝ} {g₀ E : ℕ}
    {G : ∀ b : Five 6, Family b (P^g₀) M r N U} {A : Universal G L}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 6)} {sub : CoefficientSpace 6 → κ → Prop} {j : κ}
    (hr : 1 ≤ r) (hP : 2 ≤ P) (hQ : P ≤ Q) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hE : n*24 ≤ E) (ha : ∀ b, (G b).agenda = mixedAgenda 6)
    (hst : LongPoints (P^g₀) U B r e) (hd : DSelected A q ℓ g S sub j e) :
    LeftCover k g₀ (9+3*(n*24)+n*24+n*24) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  apply assigned_jet_cover (m:=samples) hP hQ (by omega) hE ha
  refine ⟨hd,stepSize B ((2:ℝ)^e),?_⟩
  intro Y _ X b l hb _ _ σ f ψ ht hs
  exact hs.from_stop hb hr ht.sign hP hpow hB hU hH hn hst

#print axioms OnJetSlot.from_stop
#print axioms section_cover
end PaperII.SVChart
end

/-! Long original-frame cover on the actual regular d allocation.
All size exponents depend only on the common preparation and the seven
finite determinants. The coefficient phase may vary inside a fixed bin. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.SexticD
open scoped Classical
namespace PaperII.SVChart

variable {κ ρ : Type} {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 6, Family b K M r N U}

theorem selected_of_branch (A : Universal G L) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ)
    (g : κ → Gp) (S : Set (CoefficientSpace 6)) (sub : CoefficientSpace 6 → κ → Prop)
    (j : κ) (e : ℕ)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) :
    DSelected A q ℓ g S sub j e := by
  rintro Y ⟨hy,hsub,⟨i,t,l⟩,⟨_,hx⟩,hl⟩
  obtain ⟨b,hb,hx'⟩ := hd Y hy hsub
  have he := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  exact ⟨b,l,hb,hx,hl⟩

def needed (k g : ℕ) := max (k+13) (significantExponent g)

theorem actual_long_points {k e g : ℕ} {P : ℝ} {C : Five 6 → ℝ}
    (hP : 2 ≤ P) (hK : 1 ≤ K) (hU : 0 ≤ U) (hr : 1 ≤ r)
    (hc : ComparisonBound 6 r K U C (P^g))
    (hH : (P^(needed k g))^24 ≤ (2:ℝ)^e) :
    LongPoints K U (P^(needed k g)) r e := by
  intro _ _ _ _ _ _ _ _ _ hb hj hest y hy
  exact hj.long_stopped hest (@stopped_lower) hc hb hK hP hr hU
    (le_max_right _ _) hH y hy

def boxPower (n : ℕ) := 9 + 3*(n*24) + n*24 + n*24

theorem actual_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 6}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 6)} {sub : CoefficientSpace 6 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (mixedAgenda 6) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y)
    (hE : needed k T.chartPower * 24 ≤ E)
    (hH : P^(needed k T.chartPower * 24) ≤ (2:ℝ)^e) :
    let n := needed k T.chartPower
    LeftCover k T.grid (boxPower n) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  intro n
  rw [pow_mul] at hH
  have hn : k+13 ≤ n := le_max_left _ _
  have h8 : 8 ≤ P^n := calc
    _ ≤ P^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact section_cover m hr hP hQ rfl h8
    ((abs_of_nonneg hU).le.trans (significant_width hres.compare hP (le_max_right _ _)))
    hH hn hE (fun b => (hres.roster b).1)
    (actual_long_points hP (one_le_pow₀ (by linarith)) hU hr hres.compare hH)
    (selected_of_branch A q ℓ g S sub j e hd)

#print axioms selected_of_branch
#print axioms actual_long_points
#print axioms actual_cover
end PaperII.SVChart
end
