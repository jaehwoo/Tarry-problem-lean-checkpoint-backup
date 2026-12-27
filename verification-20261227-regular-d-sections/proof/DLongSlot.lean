import DWidths
import DStoppedPoint

/-! Select a common spacing by row. The input at the corrected anchor
has no estimates on the normalized path away from that point. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.DChart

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

variable {R M U P B σ : ℝ} {b : Five 4} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 4} {z : Gp}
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
end PaperII.DChart
