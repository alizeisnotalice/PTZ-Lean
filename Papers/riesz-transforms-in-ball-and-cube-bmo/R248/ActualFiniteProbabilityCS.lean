import R248.ActualCubeProbability

/-! Finite-vector integral Cauchy-Schwarz on a genuine probability space.
The proof completes squares and includes the zero-energy case. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem finite_probability_CS {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {k:ℕ} (a b:Fin k→α→ℝ) (ha:∀ i,Measurable (a i)) (hb:∀ i,Measurable (b i))
    {A B:ℝ} (hA:0≤A) (hB:0≤B) (haB:∀ i x,|a i x|≤A) (hbB:∀ i x,|b i x|≤B):
    |∑ i,∫ x,a i x*b i x ∂μ|≤Real.sqrt (∑ i,∫ x,(a i x)^2 ∂μ)*Real.sqrt (∑ i,∫ x,(b i x)^2 ∂μ):=by
  let U:=∑ i,∫ x,(a i x)^2 ∂μ
  let V:=∑ i,∫ x,(b i x)^2 ∂μ
  let W:=∑ i,∫ x,a i x*b i x ∂μ
  have hU:0≤U:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hV:0≤V:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hI (i:Fin k):Integrable (fun x=>(a i x)^2) μ:=
    bounded_prob_integrable ((ha i).pow_const (2:ℕ)) (sq_nonneg _) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (haB i x) 2)
  have hJ (i:Fin k):Integrable (fun x=>(b i x)^2) μ:=
    bounded_prob_integrable ((hb i).pow_const (2:ℕ)) (sq_nonneg _) (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hbB i x) 2)
  have hK (i:Fin k):Integrable (fun x=>a i x*b i x) μ:=
    bounded_prob_integrable ((ha i).mul (hb i)) (mul_nonneg hA hB)
      (fun x=>by rw [abs_mul];exact mul_le_mul (haB i x) (hbB i x) (abs_nonneg _) hA)
  have H:∀ c:ℝ,0≤U-2*c*W+c^2*V:=by
    intro c
    have h0:∀ i:Fin k,0≤(∫ x,(a i x-c*b i x)^2 ∂μ):=fun i=>integral_nonneg fun _=>sq_nonneg _
    have hE:∀ i:Fin k,(∫ x,(a i x-c*b i x)^2 ∂μ)=
        (∫ x,(a i x)^2 ∂μ)-2*c*(∫ x,a i x*b i x ∂μ)+c^2*(∫ x,(b i x)^2 ∂μ):=by
      intro i
      have he:(fun x=>(a i x-c*b i x)^2)=(fun x=>(a i x)^2-2*c*(a i x*b i x)+c^2*(b i x)^2):=funext fun x=>by ring
      have hQ:Integrable (fun x=>(a i x)^2-2*c*(a i x*b i x)) μ:=(hI i).sub ((hK i).const_mul _)
      rw [he,integral_add hQ ((hJ i).const_mul _),integral_sub (hI i) ((hK i).const_mul _),integral_const_mul,integral_const_mul]
    have hS:0≤∑ i,(∫ x,(a i x-c*b i x)^2 ∂μ):=Finset.sum_nonneg fun i _=>h0 i
    simp_rw [hE,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hS
    exact hS
  have hW:W^2≤U*V:=by
    by_cases h:V=0
    · have hw:W=0:=by
        by_contra hw
        have H1:=H ((U+1)/(2*W))
        rw [h,mul_zero,add_zero] at H1
        have he:2*((U+1)/(2*W))*W=U+1:=by field_simp [hw];ring
        rw [he] at H1
        linarith
      rw [h,hw];norm_num
    · have hv:0<V:=lt_of_le_of_ne hV (Ne.symm h)
      have H1:=H (W/V)
      have H2:0≤(U-2*(W/V)*W+(W/V)^2*V)*V:=mul_nonneg H1 hv.le
      have he:(U-2*(W/V)*W+(W/V)^2*V)*V=U*V-W^2:=by field_simp [h];ring
      rw [he] at H2
      linarith
  change |W|≤Real.sqrt U*Real.sqrt V
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hU,Real.sq_sqrt hV]
  exact hW

end
end R248.Actual
