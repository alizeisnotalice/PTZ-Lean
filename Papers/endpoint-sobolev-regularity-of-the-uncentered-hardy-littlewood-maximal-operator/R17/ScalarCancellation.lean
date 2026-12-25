import R17.Foundations

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- A literal cancellation of a finite signed density. The total residual
and error norms add to the input norm, and the zero-mass error and
sign-definite remainder never create new pointwise support. -/
structure DensitySplit (μ : Measure Z) (f : Z→ℝ) where
  rem : Z→ℝ
  err : Z→ℝ
  rem_integrable : Integrable rem μ
  err_integrable : Integrable err μ
  split : ∀ x, rem x+err x=f x
  zero_err : ∫ x,err x ∂μ=0
  rem_mass : ∫ x,rem x ∂μ=∫ x,f x ∂μ
  rem_nonneg : (0≤∫ x,f x ∂μ) → ∀x,0≤rem x
  rem_nonpos : ((∫ x,f x ∂μ)≤0) → ∀x,rem x≤0
  norm_split : ∀ x, |rem x|+|err x|=|f x|
  rem_support : Function.support rem⊆Function.support f
  err_support : Function.support err⊆Function.support f

lemma densitySplit_norm {f : Z→ℝ} (S : DensitySplit μ f) :
    (∫ x,|S.rem x| ∂μ)+(∫ x,|S.err x| ∂μ)=∫ x,|f x| ∂μ := by
  rw [←integral_add S.rem_integrable.abs S.err_integrable.abs]
  exact integral_congr_ae (Eventually.of_forall S.norm_split)

/-- Positive total mass case of the proportional cancellation in §5.1. -/
theorem density_split_nonneg {f : Z→ℝ} (hf : Integrable f μ)
    (hF : 0≤∫ x,f x ∂μ) : Nonempty (DensitySplit μ f) := by
  classical
  let p : Z→ℝ := fun x=>(|f x|+f x)/2
  let n : Z→ℝ := fun x=>(|f x|-f x)/2
  have hp : Integrable p μ := (hf.abs.add hf).div_const 2
  have hn : Integrable n μ := (hf.abs.sub hf).div_const 2
  have hp0 : ∀x,0≤p x := by intro x; dsimp [p]; linarith [neg_abs_le (f x)]
  have hn0 : ∀x,0≤n x := by intro x; dsimp [n]; linarith [le_abs_self (f x)]
  have hpn : ∀x,p x-n x=f x := by intro x; dsimp [p,n]; ring
  let P:=∫ x,p x ∂μ
  let N:=∫ x,n x ∂μ
  have hP : 0≤P := integral_nonneg hp0
  have hN : 0≤N := integral_nonneg hn0
  have hmass : P-N=∫ x,f x ∂μ := by
    dsimp [P,N]
    rw [←integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall hpn)
  have hNP : N≤P := by linarith
  by_cases hz:P=0
  · have hzero : ∫ x,f x ∂μ=0 := by linarith
    refine ⟨{
      rem := fun _=>0
      err := f
      rem_integrable := integrable_zero _ _ _
      err_integrable := hf
      split := by simp
      zero_err := hzero
      rem_mass := by simp [hzero]
      rem_nonneg := by simp
      rem_nonpos := by simp
      norm_split := by simp
      rem_support := by simp
      err_support := Subset.rfl }⟩
  · have hPpos : 0<P := lt_of_le_of_ne hP (Ne.symm hz)
    let c := N/P
    have hc0 : 0≤c := div_nonneg hN hP
    have hc1 : c≤1 := (div_le_one hPpos).mpr hNP
    have hcP : c*P=N := div_mul_cancel₀ _ hz
    let r : Z→ℝ := fun x=>(1-c)*p x
    let b : Z→ℝ := fun x=>c*p x-n x
    have hr : Integrable r μ := hp.const_mul _
    have hb : Integrable b μ := (hp.const_mul _).sub hn
    have hsplit : ∀x,r x+b x=f x := by
      intro x
      dsimp [r,b]
      rw [←hpn x]
      ring
    have hbm : ∫ x,b x ∂μ=0 := by
      simp only [b, integral_sub (hp.const_mul c) hn, integral_const_mul]
      change c*P-N=0
      rw [hcP,sub_self]
    have hrm : ∫ x,r x ∂μ=∫ x,f x ∂μ := by
      have H : (∫ x,r x ∂μ)+(∫ x,b x ∂μ)=∫ x,f x ∂μ := by
        rw [←integral_add hr hb]
        exact integral_congr_ae (Eventually.of_forall hsplit)
      linarith
    have hr0 : ∀x,0≤r x := fun x=>mul_nonneg (sub_nonneg.mpr hc1) (hp0 x)
    have hrneg : (∫ x,f x ∂μ)≤0 → ∀x,r x≤0 := by
      intro hf0 x
      have hPN : P=N := by linarith
      have hc : c=1 := by dsimp [c]; rw [←hPN,div_self hz]
      simp [r,hc]
    have hnorm : ∀x, |r x|+|b x|=|f x| := by
      intro x
      by_cases hx : 0≤f x
      · have hp' : p x=f x := by dsimp [p]; rw [abs_of_nonneg hx]; ring
        have hn' : n x=0 := by dsimp [n]; rw [abs_of_nonneg hx,sub_self,zero_div]
        have hb0 : 0≤b x := by rw [show b x = c*p x-n x by rfl,hn',sub_zero]; exact mul_nonneg hc0 (hp0 x)
        rw [abs_of_nonneg (hr0 x),abs_of_nonneg hb0,abs_of_nonneg hx,hsplit x]
      · have hx' : f x≤0 := le_of_not_ge hx
        have hp' : p x=0 := by dsimp [p]; rw [abs_of_nonpos hx']; ring
        have hrz : r x=0 := by simp [r,hp']
        rw [hrz,abs_zero,zero_add]
        have hb' : b x=f x := by simpa [hrz] using hsplit x
        rw [hb']
    have hrem_s : Function.support r⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [r,p,hx0]
    have herr_s : Function.support b⊆Function.support f := by
      intro x hx
      by_contra H
      have hx0 : f x=0 := by simpa [Function.mem_support] using H
      apply hx
      simp [b,p,n,hx0]
    exact ⟨⟨r,b,hr,hb,hsplit,hbm,hrm,fun _=>hr0,hrneg,hnorm,hrem_s,herr_s⟩⟩

/-- Actual scalar cancellation for every integrable signed density. -/
theorem density_split {f : Z→ℝ} (hf : Integrable f μ) :
    Nonempty (DensitySplit μ f) := by
  by_cases hF:0≤∫ x,f x ∂μ
  · exact density_split_nonneg hf hF
  · have hF' : 0≤∫ x,-f x ∂μ := by rw [integral_neg]; linarith
    obtain ⟨S⟩:=density_split_nonneg hf.neg hF'
    refine ⟨{
      rem := fun x=>-S.rem x
      err := fun x=>-S.err x
      rem_integrable := S.rem_integrable.neg
      err_integrable := S.err_integrable.neg
      split := ?_
      zero_err := by rw [integral_neg,S.zero_err,neg_zero]
      rem_mass := by rw [integral_neg,S.rem_mass]; simp only [Pi.neg_apply,integral_neg,neg_neg]
      rem_nonneg := by intro H; exact (hF H).elim
      rem_nonpos := ?_
      norm_split := by intro x; simpa [abs_neg] using S.norm_split x
      rem_support := ?_
      err_support := ?_ }⟩
    · intro x
      have h:=S.split x
      simp only [Pi.neg_apply] at h
      linarith
    · intro _ x
      exact neg_nonpos.mpr (S.rem_nonneg hF' x)
    · intro x hx
      have ht : x ∈ Function.support S.rem := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.rem_support ht
    · intro x hx
      have ht : x ∈ Function.support S.err := by simpa [Function.mem_support] using hx
      simpa [Function.mem_support] using S.err_support ht

end
end R17
