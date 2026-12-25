import R245.ActualPositiveCore
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
lemma radiusSq_smul {d:ℕ} (c:ℝ) (z:HeatSpace d):
    radiusSq (c • z)=c^2*radiusSq z := by
  unfold radiusSq
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma heatKernel_dilate {d:ℕ} (s c:ℝ) (hs:0<s) (hc:0<c) (z:HeatSpace d):
    heatKernel d s 0 z=c^d*heatKernel d (c^2*s) 0 (c • z) := by
  rw [heatKernel_exp s 0 z hs,heatKernel_exp (c^2*s) 0 (c • z) (by positivity)]
  simp only [sub_zero,radiusSq_smul]
  rw [show -(c^2*radiusSq z)/(4*(c^2*s))= -radiusSq z/(4*s) by field_simp [ne_of_gt hs,ne_of_gt hc];ring]
  have hbase:0<4*Real.pi*s:=by positivity
  have hpref:(4*Real.pi*s)^(-(d:ℝ)/2)=c^d*(4*Real.pi*(c^2*s))^(-(d:ℝ)/2):=by
    rw [show 4*Real.pi*(c^2*s)=c^2*(4*Real.pi*s) by ring,
      Real.mul_rpow (sq_nonneg _) hbase.le]
    have hcancel:c^d*(c^2)^(-(d:ℝ)/2)=1:=by
      rw [←Real.rpow_natCast c d,←Real.rpow_natCast c 2,←Real.rpow_mul hc.le,←Real.rpow_add hc,
        show (d:ℝ)+(↑(2:ℕ):ℝ)*(-(d:ℝ)/2)=0 by push_cast;ring,Real.rpow_zero]
    rw [←mul_assoc,hcancel,one_mul]
  rw [←mul_assoc,←hpref]

lemma heatR_dilate_translate {d:ℕ} (s c:ℝ) (hs:0<s) (hc:0<c) (g:HeatSpace d→ℝ) (x:HeatSpace d):
    heatR s (fun z=>g (x+c • z)) 0=heatR (c^2*s) g x := by
  have ht:0<c^2*s:=by positivity
  rw [heatR_shift (c^2*s) ht g x]
  unfold heatR
  simp only [if_neg (ne_of_gt hs),if_neg (ne_of_gt ht)]
  simp_rw [heatKernel_dilate s c hs hc,mul_assoc]
  rw [integral_const_mul]
  let F:HeatSpace d→ℝ:=fun y=>heatKernel d (c^2*s) 0 y*g (x+y)
  change c^d*(∫ z,F (c • z))=∫ z,F z
  rw [Measure.integral_comp_smul_of_nonneg volume F c (hR:=hc.le),Module.finrank_pi]
  simp only [Fintype.card_fin,Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  -- Haar factor c^{-d} cancels kernel factor c^d.
  simp only [smul_eq_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]
  field_simp [ne_of_gt (pow_pos hc d)]


lemma heatR_scaled {d:ℕ} (t:ℝ) (ht:0≤t) (g:HeatSpace d→ℝ) (x:HeatSpace d):
    heatR t g x=∫ z:HeatSpace d,heatKernel d 1 0 z*g (x+Real.sqrt t • z):=by
  by_cases h0:t=0
  · rw [h0,Real.sqrt_zero,heatR,if_pos rfl]
    simp only [zero_smul,add_zero]
    rw [integral_mul_const,heatKernel_mass _ _ zero_lt_one,one_mul]
  have htp:=lt_of_le_of_ne ht (Ne.symm h0)
  have h:=heatR_dilate_translate 1 (Real.sqrt t) zero_lt_one (Real.sqrt_pos.2 htp) g x
  rw [Real.sq_sqrt ht,mul_one,heatR,if_neg one_ne_zero] at h
  exact h.symm

/-- Actual normalized Gaussian averages, including zero time, preserve
joint continuity on any parameter set when the data have a uniform bound. -/
theorem heatR_joint_continuousOn {d:ℕ} (S:Set ℝ) (τ:ℝ→ℝ)
    (hτ:ContinuousOn τ S) (hτn:∀ s∈S,0≤τ s)
    (g:ℝ→HeatSpace d→ℝ) (hgm:∀ s,Measurable (g s))
    (hg:ContinuousOn (fun p:ℝ×HeatSpace d=>g p.1 p.2) (S×ˢ (univ:Set (HeatSpace d))))
    (M:ℝ) (hM:0≤M) (hgb:∀ s∈S,∀ y,|g s y|≤M):
    ContinuousOn (fun p:ℝ×HeatSpace d=>heatR (τ p.1) (g p.1) p.2) (S×ˢ (univ:Set (HeatSpace d))) := by
  intro p hp
  let D:=S×ˢ (univ:Set (HeatSpace d))
  let F: (ℝ×HeatSpace d)→HeatSpace d→ℝ:=fun q z=>heatKernel d 1 0 z*g q.1 (q.2+Real.sqrt (τ q.1) • z)
  have he (q:ℝ×HeatSpace d) (hq:q∈D):heatR (τ q.1) (g q.1) q.2=∫ z,F q z:=
    heatR_scaled _ (hτn q.1 hq.1) _ _
  have hFm (q:ℝ×HeatSpace d):Measurable (F q):=by
    dsimp[F]
    exact (by unfold heatKernel heat1;fun_prop : Measurable (heatKernel d 1 0)).mul
      ((hgm q.1).comp (by fun_prop))
  have hcont (z:HeatSpace d):Tendsto (fun q=>F q z) (𝓝[D] p) (𝓝 (F p z)):=by
    have hτc:ContinuousWithinAt (fun q:ℝ×HeatSpace d=>τ q.1) D p:=
      (hτ p.1 hp.1).comp continuous_fst.continuousWithinAt (fun q hq=>hq.1)
    have hc:ContinuousWithinAt (fun q:ℝ×HeatSpace d=>(q.1,q.2+Real.sqrt (τ q.1) • z)) D p:=
      continuous_fst.continuousWithinAt.prodMk
        (continuous_snd.continuousWithinAt.add ((Real.continuous_sqrt.continuousAt.comp_continuousWithinAt hτc).smul continuousWithinAt_const))
    let P:ℝ×HeatSpace d→ℝ×HeatSpace d:=fun q=>(q.1,q.2+Real.sqrt (τ q.1) • z)
    have hmap:MapsTo P D D:=fun q hq=>⟨hq.1,mem_univ _⟩
    have ho:ContinuousWithinAt (fun q:ℝ×HeatSpace d=>g q.1 q.2) D (P p):=hg _ (hmap hp)
    have hcomp:ContinuousWithinAt (fun q:ℝ×HeatSpace d=>g q.1 (q.2+Real.sqrt (τ q.1) • z)) D p:=
      ContinuousWithinAt.comp (g:=fun q:ℝ×HeatSpace d=>g q.1 q.2) (f:=P) ho hc hmap
    exact (continuousWithinAt_const.mul hcomp).tendsto
  have hlim:=tendsto_integral_filter_of_dominated_convergence
    (fun z:HeatSpace d=>M*heatKernel d 1 0 z)
    (Eventually.of_forall fun q=>(hFm q).aestronglyMeasurable)
    ((show ∀ᶠ q in 𝓝[D] p,q∈D from self_mem_nhdsWithin).mono fun q hq=>Eventually.of_forall fun z=>by
      dsimp[F];rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgb q.1 hq.1 _) (heatKernel_nonneg _ _ _))
    ((heatKernel_integrable 1 (0:HeatSpace d) zero_lt_one).const_mul M)
    (Eventually.of_forall hcont)
  change Tendsto (fun q=>heatR (τ q.1) (g q.1) q.2) (𝓝[D] p) (𝓝 (heatR (τ p.1) (g p.1) p.2))
  rw [he p hp]
  exact hlim.congr' ((show ∀ᶠ q in 𝓝[D] p,q∈D from self_mem_nhdsWithin).mono fun q hq=>(he q hq).symm)

#print axioms heatR_scaled
#print axioms heatR_joint_continuousOn
end
end R245
