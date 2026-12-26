import R248.ActualSphereFluxIdentity
import Mathlib.MeasureTheory.Function.Jacobian
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

def fluxEps (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma fluxEps_pos (n:ℕ):0<fluxEps n:=by unfold fluxEps;positivity
lemma fluxEps_le_one (n:ℕ):fluxEps n≤1:=by
  unfold fluxEps
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma fluxEps_tendsto : Tendsto fluxEps atTop (𝓝 0) := by
  convert (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1) using 1
  funext n
  simp [fluxEps]

/-- Actual cutoff volume integral converges to the genuine closed-ball integral,
with an integrable compact radial majorant. -/
lemma sphere_cut_volume_limit {d:ℕ} {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    Tendsto (fun n:ℕ=>∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) atTop
      (𝓝 (∫ x in closedBall (0:Space d) R,sphereDivergence F x)) := by
  let G:=sphereDivergence F
  let K:=closedBall (0:Space d) (Real.sqrt (R^2+1))
  have hGc:Continuous G:=sphereDivergence_cont hF
  rw [←integral_indicator measurableSet_closedBall]
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator (fun x=>‖G x‖))
  · exact Eventually.of_forall (fun n=>
      ((sphereCut_contDiff R (fluxEps n) (n:=1)).continuous.mul hGc).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈K
    · rw [indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (sphereCut_range R _ x).1]
      exact (mul_le_mul_of_nonneg_right (sphereCut_range R _ x).2 (norm_nonneg _)).trans_eq (one_mul _)
    · have hn : ¬‖x‖≤Real.sqrt (R^2+1):=fun h=>hx (by simpa [K,mem_closedBall,dist_zero_right] using h)
      have hnorm:Real.sqrt (R^2+1)<‖x‖:=lt_of_not_ge hn
      have hs : R^2+fluxEps n≤‖x‖^2 := by
        have hh:=(sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr hnorm
        rw [Real.sq_sqrt (by positivity)] at hh
        linarith [fluxEps_le_one n]
      rw [sphereCut_zero (fluxEps_pos n) x hs,zero_mul,norm_zero,indicator_of_notMem hx]
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact hGc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · apply Eventually.of_forall
    intro x
    by_cases hx:‖x‖≤R
    · have h: x∈closedBall (0:Space d) R:=by simpa [mem_closedBall,dist_zero_right]
      rw [indicator_of_mem h]
      simp_rw [sphereCut_one hR (fluxEps_pos _) x hx,one_mul]
      exact tendsto_const_nhds
    · have h:x∉closedBall (0:Space d) R:=by
        intro hm
        exact hx (by simpa [mem_closedBall,dist_zero_right] using hm)
      rw [indicator_of_notMem h]
      have hgap:0<‖x‖^2-R^2:=by
        exact sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg x)).mpr (lt_of_not_ge (show ¬‖x‖≤R from hx)))
      apply tendsto_const_nhds.congr'
      filter_upwards [fluxEps_tendsto.eventually_lt_const hgap] with n hn
      rw [sphereCut_zero (fluxEps_pos n) x (by linarith),zero_mul]

def fluxRadius (R ε t:ℝ):ℝ := Real.sqrt (R^2+ε*(1-t))
lemma fluxRadius_pos {R ε t:ℝ} (hR:0<R) (he:0<ε) (ht:t∈Icc 0 1):
    0<fluxRadius R ε t := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_sq {R ε t:ℝ} (hR:0<R) (he:0<ε) (ht:t∈Icc 0 1):
    fluxRadius R ε t^2=R^2+ε*(1-t) := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_image {R ε:ℝ} (hR:0<R) (he:0<ε):
    fluxRadius R ε '' Icc (0:ℝ) 1 = Icc R (Real.sqrt (R^2+ε)) := by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hs:=fluxRadius_sq hR he ht
    have hp:=fluxRadius_pos hR he ht
    have hε:=mul_nonneg he.le (sub_nonneg.mpr ht.2)
    have hε' := mul_nonneg he.le ht.1
    constructor
    · exact (sq_le_sq₀ hR.le hp.le).mp (by linarith)
    · apply (sq_le_sq₀ hp.le (Real.sqrt_nonneg _)).mp
      rw [hs,Real.sq_sqrt (by positivity)]
      linarith
  · intro hr
    let t:ℝ:=(R^2+ε-r^2)/ε
    have hr0:=hR.trans_le hr.1
    have hs := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg _)).mpr hr.2
    rw [Real.sq_sqrt (by positivity)] at hs
    have hs2: R^2≤r^2 := (sq_le_sq₀ hR.le hr0.le).mpr hr.1
    have ht : t∈Icc 0 1 := ⟨div_nonneg (by linarith) he.le,(div_le_one he).mpr (by linarith)⟩
    refine ⟨t,ht,?_⟩
    apply (sq_eq_sq₀ (fluxRadius_pos hR he ht).le hr0.le).mp
    rw [fluxRadius_sq hR he ht]
    unfold t
    field_simp
    ring
lemma fluxRadius_inj {R ε:ℝ} (hR:0<R) (he:0<ε):
    InjOn (fluxRadius R ε) (Icc 0 1) := by
  intro t ht s hs h
  have h1:=fluxRadius_sq hR he ht
  have h2:=fluxRadius_sq hR he hs
  rw [h] at h1
  have heq : ε*(s-t)=0:=by linarith
  exact sub_eq_zero.mp (eq_zero_or_eq_zero_of_mul_eq_zero heq |>.resolve_left he.ne') |>.symm
lemma fluxRadius_deriv {R ε:ℝ} (hR:0<R) (he:0<ε) {t:ℝ} (ht:t∈Icc 0 1):
    HasDerivAt (fluxRadius R ε) (-ε/(2*fluxRadius R ε t)) t := by
  unfold fluxRadius
  have harg := (hasDerivAt_const t (R^2)).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul ε)
  simp only [id_eq,zero_sub,mul_neg,mul_one,zero_add] at harg
  convert harg.sqrt (by
    have h:=fluxRadius_pos hR he ht
    have h2:=fluxRadius_sq hR he ht
    nlinarith) using 1 <;> ring

lemma sphere_flux_radius_substitution {d:ℕ} {R ε:ℝ} (hR:0<R) (he:0<ε) (F:Space d→Space d):
    (∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)) =
      ∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*
        (fluxRadius R ε t^(d-1)*sphereFluxAngular F (fluxRadius R ε t)) := by
  let f:ℝ→ℝ:=fun r=>(2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)
  have hrest : (∫ r in Ioi (0:ℝ),f r)=∫ r in Icc R (Real.sqrt (R^2+ε)),f r := by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr:r∈Icc R (Real.sqrt (R^2+ε))
    · rw [indicator_of_mem hr,indicator_of_mem (show r∈Ioi 0 from hR.trans_le hr.1)]
    · rw [indicator_of_notMem hr]
      by_cases hr0:0<r
      · rw [indicator_of_mem (show r∈Ioi 0 from hr0)]
        have hn : r<R ∨ Real.sqrt (R^2+ε)<r := by
          simpa only [mem_Icc,not_and_or,not_le] using hr
        rcases hn with h1|h2
        · unfold f
          rw [smoothTransition_deriv_zero_of_gt (by
            rw [lt_div_iff₀ he,one_mul]
            have h: r^2<R^2 := (sq_lt_sq₀ hr0.le hR.le).mpr h1
            linarith),mul_zero,zero_mul]
        · unfold f
          rw [smoothTransition_deriv_zero_of_lt (by
            apply div_neg_of_neg_of_pos _ he
            have h: Real.sqrt (R^2+ε)^2<r^2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hr0.le).mpr h2
            rw [Real.sq_sqrt (by positivity)] at h
            linarith),mul_zero,zero_mul]
      · exact indicator_of_notMem (show r∉Ioi 0 from hr0) _
  change (∫ r in Ioi (0:ℝ),f r)=_
  rw [hrest,←fluxRadius_image hR he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun t ht=>(fluxRadius_deriv hR he ht).hasDerivWithinAt) (fluxRadius_inj hR he)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hr:=fluxRadius_pos hR he ht
  unfold f
  simp only [smul_eq_mul,abs_div,abs_neg,abs_of_pos he,abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hr)]
  rw [fluxRadius_sq hR he ht,show (R^2+ε-(R^2+ε*(1-t)))/ε=t by field_simp;ring]
  field_simp [he.ne',hr.ne'] <;> ring

lemma sphere_flux_angular_limit {d:ℕ} {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:Continuous F) :
    Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
      (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t))) atTop
      (𝓝 (R^(d-1)*sphereFluxAngular F R)) := by
  let G : ℝ→ℝ := fun r=>r^(d-1)*sphereFluxAngular F r
  have hGc:Continuous G:= (continuous_id.pow _).mul (sphereFluxAngular_cont hF)
  have htarget : (∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*G R)=G R := by
    rw [integral_mul_const,setIntegral_congr_set Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>((Real.smoothTransition.contDiff (n:=1)).differentiable le_rfl t).hasDerivAt)
      (smoothTransition_deriv_cont.intervalIntegrable 0 1)
    rw [h,Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero,one_mul]
  change Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*G (fluxRadius R (fluxEps n) t)) _ (𝓝 (G R))
  rw [←htarget]
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=R) (b:=Real.sqrt (R^2+1))).exists_bound_of_continuousOn hGc.continuousOn
  have hRmem:R∈Icc R (Real.sqrt (R^2+1)):=⟨le_rfl,by
    apply (sq_le_sq₀ hR.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)];linarith⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖deriv Real.smoothTransition t‖*M)
  · exact Eventually.of_forall (fun n=> (smoothTransition_deriv_cont.mul
      (hGc.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))))).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr := fluxRadius_pos hR (fluxEps_pos n) ht
    have hrSq := fluxRadius_sq hR (fluxEps_pos n) ht
    have hmem:fluxRadius R (fluxEps n) t∈Icc R (Real.sqrt (R^2+1)) := by
      constructor
      · apply (sq_le_sq₀ hR.le hr.le).mp
        rw [hrSq]
        exact le_add_of_nonneg_right (mul_nonneg (fluxEps_pos n).le (sub_nonneg.mpr ht.2))
      · apply (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp
        rw [hrSq,Real.sq_sqrt (by positivity)]
        have h1 : fluxEps n*(1-t)≤1:=mul_le_one₀ (fluxEps_le_one n) (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hmem) (norm_nonneg _)
  · exact (smoothTransition_deriv_cont.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr : Tendsto (fun n:ℕ=>fluxRadius R (fluxEps n) t) atTop (𝓝 R) := by
      unfold fluxRadius
      have hh : Tendsto (fun n:ℕ=>R^2+fluxEps n*(1-t)) atTop (𝓝 (R^2)) := by
        simpa using (tendsto_const_nhds (x:=R^2)).add (fluxEps_tendsto.mul_const (1-t))
      have h := (Real.continuous_sqrt.continuousAt (x:=R^2)).tendsto.comp hh
      simpa [Real.sqrt_sq hR.le] using h
    exact tendsto_const_nhds.mul (hGc.continuousAt.tendsto.comp hr)

/-- Actual divergence theorem on a true Euclidean ball, proved from global
compact-support IBP and polar cutoffs. No assumed spherical integration formula. -/
theorem sphere_ball_flux {d:ℕ} (hd:0<d) {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x in ball (0:Space d) R,sphereDivergence F x) =
      R^(d-1)*sphereFluxAngular F R := by
  have h1:=sphere_cut_volume_limit hR hF
  have h2:=sphere_flux_angular_limit hR hF.continuous
  have heq (n:ℕ) :
      (∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) =
      ∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
        (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t)) := by
    rw [sphere_cut_flux_identity R (fluxEps_pos n) hF,
      sphere_flux_polar hd R (fluxEps_pos n) hF.continuous,
      sphere_flux_radius_substitution hR (fluxEps_pos n)]
  simp_rw [heq] at h1
  have he:=tendsto_nhds_unique h1 h2
  rw [←he]
  apply setIntegral_congr_set
  letI : Nontrivial (Space d) := by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall (Measure.addHaar_closedBall_eq_addHaar_ball volume _ _).le measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top.ne)

#print axioms sphere_ball_flux
end
end R248.Actual
