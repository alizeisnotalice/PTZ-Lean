import R256.ActualFiniteLuxContinuity
import R256.ActualCondExpSimple

/-! Genuine finite-path measurable critical variation and squared L²
continuity under endpoint perturbations, with no stochastic premise. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem finiteLuxReal_measurable (m:ℕ→Ω→H) (hm:∀ k,Measurable (m k)) (N:ℕ) :
    Measurable (fun x=>finiteLuxReal (fun k=>m k x) N) := by
  unfold finiteLuxReal
  apply Measurable.ennreal_toReal
  unfold discreteIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i,π i∈Icc (0:ℕ) N
  · simpa [hπ,psiAlpha_one_eq] using measurable_luxPartition_PsiAlpha (α:=1) (by norm_num) m π hm
  · simp only [if_neg hπ]; exact measurable_const

theorem finiteLuxReal_le_total (m:ℕ→H) (N:ℕ) :
    finiteLuxReal m N≤∑ k∈Finset.range N,‖m (k+1)-m k‖ := by
  unfold finiteLuxReal
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (discreteIntervalLux_le_totalVariation m N)
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>norm_nonneg _))] at H

theorem finiteLuxReal_memLp (μ:Measure Ω) (m:ℕ→Ω→H) (N:ℕ)
    (hm:∀ k,Measurable (m k)) (hLp:∀ k≤N,MemLp (m k) 2 μ) :
    MemLp (fun x=>finiteLuxReal (fun k=>m k x) N) 2 μ := by
  let G := fun x=>∑ k∈Finset.range N,‖m (k+1) x-m k x‖
  have hG:MemLp G 2 μ := memLp_finset_sum _ (fun k hk=>
    ((hLp (k+1) (by have H:=Finset.mem_range.mp hk; omega)).sub
      (hLp k (Finset.mem_range.mp hk).le)).norm)
  exact hG.mono' (finiteLuxReal_measurable m hm N).aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (finiteLuxReal_nonneg _ _)]; exact finiteLuxReal_le_total _ _))

theorem finiteLuxReal_diff_sq_integral (μ:Measure Ω) (m z:ℕ→Ω→H) (N:ℕ)
    (hm:∀ k,Measurable (m k)) (hz:∀ k,Measurable (z k))
    (hmLp:∀ k≤N,MemLp (m k) 2 μ) (hzLp:∀ k≤N,MemLp (z k) 2 μ)
    {e:ℝ} (he:0≤e)
    (herror:∀ k≤N,(∫ x,‖m k x-z k x‖^2 ∂μ)≤e) :
    (∫ x,(finiteLuxReal (fun k=>m k x) N-finiteLuxReal (fun k=>z k x) N)^2 ∂μ)≤
      4*(N:ℝ)^2*e := by
  let U:=fun x=>finiteLuxReal (fun k=>m k x) N
  let V:=fun x=>finiteLuxReal (fun k=>z k x) N
  let E:=fun k x=>‖m k x-z k x‖^2
  have hU := finiteLuxReal_memLp μ m N hm hmLp
  have hV := finiteLuxReal_memLp μ z N hz hzLp
  have hI (k:ℕ) (hk:k≤N) : Integrable (E k) μ :=
    (memLp_two_iff_integrable_sq_norm ((hmLp k hk).sub (hzLp k hk)).1).mp ((hmLp k hk).sub (hzLp k hk))
  have hUV : Integrable (fun x=>(U x-V x)^2) μ :=
    (memLp_two_iff_integrable_sq (hU.sub hV).1).mp (hU.sub hV)
  have hpoint (x:Ω) : (U x-V x)^2≤(2*(N:ℝ))*∑ k∈Finset.range N,(E (k+1) x+E k x) := by
    let d := fun k=> (m k x-z k x)
    let a := fun k=>‖d (k+1)-d k‖
    have H:=finiteLuxReal_diff (fun k=>m k x) (fun k=>z k x) N
    change |U x-V x|≤∑ k∈Finset.range N,a k at H
    have H0:=mul_self_le_mul_self (abs_nonneg _) H
    rw [←pow_two,sq_abs,←pow_two] at H0
    have HCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _=>(1:ℝ)) a
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at HCS
    have H2 (k:ℕ) : a k^2≤2*(E (k+1) x+E k x) := by
      have HH:=mul_self_le_mul_self (norm_nonneg (d (k+1)-d k)) (norm_sub_le (d (k+1)) (d k))
      dsimp [a,E]
      nlinarith [sq_nonneg (‖d (k+1)‖-‖d k‖)]
    calc
      _≤(∑ k∈Finset.range N,a k)^2 := H0
      _≤(N:ℝ)*∑ k∈Finset.range N,a k^2 := HCS
      _≤(N:ℝ)*∑ k∈Finset.range N,2*(E (k+1) x+E k x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>H2 k)) (by positivity)
      _=_ := by rw [←Finset.mul_sum]; ring
  have hEI : Integrable (fun x=>∑ k∈Finset.range N,(E (k+1) x+E k x)) μ :=
    integrable_finset_sum (Finset.range N) (fun k hk=>
      (hI (k+1) (by have H:=Finset.mem_range.mp hk; omega)).add (hI k (Finset.mem_range.mp hk).le))
  have HI := integral_mono_ae hUV (hEI.const_mul (2*(N:ℝ))) (Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_finset_sum (f:=fun k x=>E (k+1) x+E k x) _ (fun k hk=>
    (hI (k+1) (by have H:=Finset.mem_range.mp hk; omega)).add (hI k (Finset.mem_range.mp hk).le))] at HI
  apply HI.trans
  have HH : (∑ k∈Finset.range N,∫ x,E (k+1) x+E k x ∂μ)≤∑ k∈Finset.range N,2*e := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [integral_add (hI (k+1) (by omega)) (hI k hkn.le)]
    exact (add_le_add (herror (k+1) (by omega)) (herror k hkn.le)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left HH (by positivity)).trans_eq ?_
  simp
  ring

theorem actual_square_with_error (x y η:ℝ) (hη:0<η) :
    x^2≤(1+η)*y^2+(1+η⁻¹)*(x-y)^2 := by
  have he : (((1+η)*y^2+(1+η⁻¹)*(x-y)^2)-x^2)*η=(η*y-(x-y))^2 := by
    field_simp [hη.ne'] <;> ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg _) hη)

theorem actual_remove_two_error_parameters (U B C:ℝ)
    (h:∀ η>0,∀ ε>0,U≤(1+η)*B+(1+η⁻¹)*C*ε^2) : U≤B := by
  let e := fun n:ℕ=>1/(n+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n:ℕ):0<e n := by dsimp [e]; positivity
  have Hη (η:ℝ) (hη:0<η) : U≤(1+η)*B := by
    have H := (tendsto_const_nhds (x:=(1+η)*B)).add (tendsto_const_nhds.mul (he.pow 2) : Tendsto
      (fun n=>(1+η⁻¹)*C*(e n)^2) atTop (𝓝 (((1+η⁻¹)*C)*0^2)))
    have H' : Tendsto (fun n=>(1+η)*B+(1+η⁻¹)*C*(e n)^2) atTop (𝓝 ((1+η)*B)) := by
      simpa using H
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds H' (fun n=>h η hη (e n) (hp n))
  have H : Tendsto (fun n=>(1+e n)*B) atTop (𝓝 B) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add he).mul (tendsto_const_nhds (x:=B))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds H (fun n=>Hη (e n) (hp n))

end
end R256.Actual
