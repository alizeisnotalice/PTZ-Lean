import GridSqrt.BinomialTail

/-! All literal clauses of public Lemma 3.1, including its actual
conditional mean. Draft only. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Real Finset
open scoped ENNReal BigOperators

theorem conditional_newCount_mean {n m j h : ℕ}
    (hn : 0<n) (hm : 4≤m) (hjh : j+h≤lastScale n m)
    (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    (∫ w,(newCount j h w:ℝ) ∂conditionedLaw n m j D)=
      (n:ℝ)*F (pAt n j) (pAt n h) := by
  have hj : j≤lastScale n m := by omega
  let μ := conditionedLaw n m j D
  letI : IsProbabilityMeasure μ := conditioned_grid_probability hn hm hj hp D
  let ν := conditionedFactor n m j D
  letI (i : Fin n) := conditionedFactor_probability hn hm hj hp D i
  let S := Finset.univ \ D
  let A := oldDouble m (pAt n (j+h))
  let q := F (pAt n j) (pAt n h)/(1-pAt n j)
  have hA : MeasurableSet A := oldDouble_measurable _ _
  have he : (fun w : RawGrid n m=>(newCount j h w:ℝ)) =ᵐ[μ]
      (fun w=>∑ i∈S,if w i∈A then (1:ℝ) else 0) := by
    filter_upwards [newCount_ae_occurrence (h:=h) hn hm hj hp D] with w hw
    rw [hw]
    unfold occurrenceCount occurrencePattern
    rw [←Finset.sum_filter,Finset.sum_const]
    simp [S,A]
  have hq (i : Fin n) (hi : i∈S) : (ν i).real A=q := by
    have hi' := (Finset.mem_sdiff.mp hi).2
    unfold ν conditionedFactor A
    rw [if_neg hi',pAt_add]
    exact conditional_single_future (p:=pAt n j) (u:=pAt n h) hm hp.le (pAt_nonneg _ _)
      (by rw [←pAt_add]; exact pAt_le_P hn hm hjh)
  have heval (i : Fin n) : μ.map (Function.eval i)=ν i := by
    change (conditionedLaw n m j D).map _=_
    rw [conditioned_grid_product hn hm hj hp D,Measure.pi_map_eval]
    simp [ν,measure_univ]
  have hproj (i : Fin n) : Measurable (fun w : RawGrid n m => w i) :=
    measurable_pi_apply i
  have hindicator (i : Fin n) :
      (fun w : RawGrid n m=>if w i∈A then (1:ℝ) else 0)=
        ((Function.eval i) ⁻¹' A).indicator (fun _ : RawGrid n m=>(1:ℝ)) := by
    funext w
    by_cases hw : w i∈A
    · simp [hw,Function.eval]
    · simp [hw,Function.eval]
  have hint (i : Fin n) : Integrable (fun w : RawGrid n m=>if w i∈A then (1:ℝ) else 0) μ := by
    rw [hindicator]
    exact (integrable_const 1).indicator ((hproj i) hA)
  change (∫ w,(newCount j h w:ℝ) ∂μ)=_
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _=>hint i)]
  have hterm (i : Fin n) (hi : i∈S) :
      (∫ w : RawGrid n m,if w i∈A then (1:ℝ) else 0 ∂μ)=q := by
    rw [hindicator]
    rw [integral_indicator_const _ ((hproj i) hA),smul_eq_mul,mul_one]
    change (μ ((Function.eval i) ⁻¹' A)).toReal=q
    rw [←Measure.map_apply (hproj i) hA,heval]
    exact hq i hi
  rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul]
  have hcard : S.card=n-j := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),Finset.card_univ,Fintype.card_fin,hD]
  rw [hcard]
  exact conditional_mean_identity hn hm hjh

/-- Transition probability and all uniform scalar bounds of the paper,
on the whole triangle 0≤p≤P and 0≤u≤P-p. -/
theorem paper_lemma_3_1_transition {m : ℕ} (hm : 4≤m) {p u : ℝ}
    (hp : 0≤p) (hu : 0≤u) (hpu : p+u≤P m) :
    (coordLaw m ((2:ℝ)^p)).real (transitionEvent m p u)=F p u ∧
    |F p u-gamma0 p*u|≤2*u^2 ∧
    F p u≤a m*((2:ℝ)^u-1) ∧
    a m*((2:ℝ)^u-1)≤rho m*u ∧ 0<rho m ∧ rho m<1 := by
  have hp1 : p≤1 := by linarith [P_lt_one hm]
  have hu1 : u≤1 := by linarith [P_lt_one hm]
  exact ⟨raw_transition_probability hm hp hu hpu,
    F_quadratic hp hp1 hu hu1,F_upper hm hp hu hpu,
    secant_bound hm hu (by linarith),(rho_bounds hm).1,(rho_bounds hm).2⟩

/-- Literal binomial PMF and mean clause of Lemma 3.1. -/
theorem paper_lemma_3_1_conditional {n m j h : ℕ}
    (hn : 0<n) (hm : 4≤m) (hjh : j+h≤lastScale n m)
    (hp : 0<pAt n j) (D : Finset (Fin n)) (hD : D.card=j) :
    (∀ k, (conditionedLaw n m j D).real {w | newCount j h w=k}=
      binWeight (n-j) (F (pAt n j) (pAt n h)/(1-pAt n j)) k) ∧
    (∫ w,(newCount j h w:ℝ) ∂conditionedLaw n m j D)=
      (n:ℝ)*F (pAt n j) (pAt n h) :=
  ⟨fun k=>conditioned_newCount_binomial hn hm hjh hp D hD k,
    conditional_newCount_mean hn hm hjh hp D hD⟩

end GridSqrt
