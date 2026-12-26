import R256.ActualWindowBound

namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators

theorem continuousOn_psi : ContinuousOn orliczPsi (Ici 0) := by
  intro u hu
  have hu0 : 0≤u := hu
  have hI := intervalIntegrable_orliczPsi (show 0≤u+1 by linarith)
  have hin : IntegrableOn (fun t : ℝ=>2*t/orliczL t) (uIcc 0 (u+1)) := by
    rw [uIcc_of_le (show (0:ℝ)≤u+1 by linarith)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (show (0:ℝ)≤u+1 by linarith)).mp hI
  have hcont := intervalIntegral.continuousOn_primitive_interval hin
  rw [uIcc_of_le (show (0:ℝ)≤u+1 by linarith)] at hcont
  have huI : u∈Icc 0 (u+1) := ⟨hu0,by linarith⟩
  apply (hcont u huI).mono_of_mem_nhdsWithin
  have hN : Iio (u+1) ∈ nhdsWithin u (Ici 0) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [hN,self_mem_nhdsWithin] with x hx hx'
  exact ⟨hx',le_of_lt hx⟩

theorem psi_hasDerivAt {u : ℝ} (hu : 0<u) :
    HasDerivAt orliczPsi (2*u/orliczL u) u := by
  unfold orliczPsi
  apply intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_orliczPsi hu.le)
  · have hm : Measurable (fun t : ℝ=>2*t/orliczL t) := by unfold orliczL; fun_prop
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  · have hL : ContinuousAt orliczL u := by
      unfold orliczL
      have h1 : ContinuousAt (fun s : ℝ=>Real.exp (Real.exp 1)+1/s) u :=
        continuousAt_const.add (continuousAt_const.div continuousAt_id hu.ne')
      have h2 := h1.log (ne_of_gt (show 0<Real.exp (Real.exp 1)+1/u by positivity))
      exact h2.log (ne_of_gt (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg hu)))
    exact ((continuous_const.mul continuous_id).continuousAt).div hL (orliczL_pos hu).ne'

theorem psi_convex : ConvexOn ℝ (Ici 0) orliczPsi := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuousOn_psi
  · rw [interior_Ici]
    intro u hu
    exact (psi_hasDerivAt hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu v hv huv
    rw [(psi_hasDerivAt hu).deriv,(psi_hasDerivAt hv).deriv]
    have hu0 : 0<u := hu
    have hv0 : 0<v := hv
    exact (div_le_div_of_nonneg_left (by positivity : 0≤2*u) (orliczL_pos hv0)
      (orliczL_antitone hu0 huv)).trans
        (div_le_div_of_nonneg_right (by linarith) (orliczL_pos hv0).le)

theorem psi_modular_triangle {n : ℕ} (x y : Fin n→ℝ) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hX : ∑ i, orliczPsi (x i/a)≤1) (hY : ∑ i, orliczPsi (y i/b)≤1) :
    ∑ i, orliczPsi ((x i+y i)/(a+b))≤1 := by
  have hab : 0<a+b := by positivity
  have hw1 : 0≤a/(a+b) := by positivity
  have hw2 : 0≤b/(a+b) := by positivity
  have hw : a/(a+b)+b/(a+b)=1 := by field_simp [hab.ne']
  calc ∑ i, orliczPsi ((x i+y i)/(a+b))
      ≤ ∑ i, (a/(a+b)*orliczPsi (x i/a)+b/(a+b)*orliczPsi (y i/b)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := psi_convex.2 (show x i/a∈Ici 0 from div_nonneg (hx i) ha.le)
          (show y i/b∈Ici 0 from div_nonneg (hy i) hb.le) hw1 hw2 hw
        simp only [smul_eq_mul] at h
        convert h using 2 <;> field_simp [ha.ne',hb.ne',hab.ne'] <;> ring
    _ = a/(a+b)*(∑ i, orliczPsi (x i/a)) + b/(a+b)*(∑ i, orliczPsi (y i/b)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ a/(a+b)+b/(a+b) := by
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hX hw1)
                      (by simpa using mul_le_mul_of_nonneg_left hY hw2)
    _ = 1 := hw

end R256.Actual
