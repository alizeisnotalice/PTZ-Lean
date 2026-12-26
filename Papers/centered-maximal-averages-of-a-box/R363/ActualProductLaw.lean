import R363.ActualCoordMeasure
import R363.Occupation
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma BFun_eq_loss_indicator {s r:ℝ} (hs:0<s) (hr:0<r) (x:ℝ):
    BFun s r x=if 0 < coordLoss s r x then 1 else 0:=by
  classical
  by_cases h:isSloping s r x
  · have hm0:0 < mFun s r x:=(mFun_pos_iff hs hr).mpr h.2
    have hm1:mFun s r x<1:=by
      rw [mFun_eq_slope hs hr h]
      apply (div_lt_one (by positivity:0<2*min s r)).mpr
      rcases le_total s r with he|he
      · rw [min_eq_left he]
        have H:=h.1;rw [abs_of_nonpos (sub_nonpos.mpr he)] at H;linarith
      · rw [min_eq_right he]
        have H:=h.1;rw [abs_of_nonneg (sub_nonneg.mpr he)] at H;linarith
    rw [BFun_eq_one_of_slope h,if_pos (show 0 < coordLoss s r x from neg_pos.mpr (Real.log_neg hm0 hm1))]
  · by_cases hP:|x|≤|s-r|
    · rw [BFun_eq_zero_of_plateau hP,coordLoss,mFun_eq_one_of_le hs hr hP,Real.log_one,neg_zero,if_neg (not_lt.mpr le_rfl)]
    · have hZ:s+r≤|x|:=le_of_not_gt (fun hc=>h ⟨lt_of_not_ge hP,hc⟩)
      rw [BFun_eq_zero_of_ge hZ,coordLoss,mFun_eq_zero_of_ge hZ,Real.log_zero,neg_zero,if_neg (not_lt.mpr le_rfl)]

def physicalMeasure {d:ℕ} (C:BoxChain d) (l:ℝ):Measure (Fin d→ℝ):=
  volume.withDensity (fun x=>ENNReal.ofReal (avgFun C l x/boxVol C))

lemma physicalDensity_product {d:ℕ} (C:BoxChain d) (l:ℝ) (x:Fin d→ℝ):
    avgFun C l x/boxVol C=∏ i,coordDensity (C.s i) (C.r i l) (x i):=by
  unfold avgFun boxVol coordDensity
  rw [Finset.prod_div_distrib]

theorem physicalMeasure_eq_pi {d:ℕ} (C:BoxChain d) (l:ℝ):
    physicalMeasure C l=Measure.pi (fun i=>coordMeasure (C.s i) (C.r i l)):=by
  classical
  letI (i:Fin d):IsProbabilityMeasure (coordMeasure (C.s i) (C.r i l)):=coordMeasure_prob (C.hs_pos i) (C.hr_pos i l)
  apply (Measure.pi_eq ?_).symm
  intro R hR
  let D:=fun i:Fin d=>coordDensity (C.s i) (C.r i l)
  have hDint (i:Fin d):Integrable ((R i).indicator (D i)):= (coordDensity_integrable (C.hs_pos i) (C.hr_pos i l)).indicator (hR i)
  have hDpos (i:Fin d) (x:ℝ):0≤D i x:=coordDensity_nonneg (C.hs_pos i) (C.hr_pos i l) x
  have hF:Integrable (fun x:Fin d→ℝ=>∏ i,(R i).indicator (D i) (x i)):=Integrable.fintype_prod hDint
  have hF0 (x:Fin d→ℝ):0≤∏ i,(R i).indicator (D i) (x i):=
    prod_nonneg fun i _=>indicator_nonneg (fun _ _=>hDpos i _) _
  have hM:MeasurableSet (Set.pi univ R):= MeasurableSet.univ_pi hR
  have hEi (x:Fin d→ℝ):(Set.pi univ R).indicator (fun x=>avgFun C l x/boxVol C) x=
      ∏ i,(R i).indicator (D i) (x i):=by
    by_cases h:x∈Set.pi univ R
    · rw [indicator_of_mem h,physicalDensity_product]
      exact prod_congr rfl (fun i _=> (indicator_of_mem (h i (mem_univ i)) _).symm)
    · rw [indicator_of_notMem h]
      have h' : ∃ i:Fin d,x i∉R i:=by
        by_contra! hh
        exact h (fun i _=>hh i)
      obtain ⟨i,hi⟩:=h'
      exact (prod_eq_zero (mem_univ i) (indicator_of_notMem hi _)).symm
  unfold physicalMeasure
  rw [withDensity_apply _ hM,←lintegral_indicator hM]
  have hFof (x:Fin d→ℝ):(Set.pi univ R).indicator (fun x=>ENNReal.ofReal (avgFun C l x/boxVol C)) x=
      ENNReal.ofReal (∏ i,(R i).indicator (D i) (x i)):=by
    rw [←hEi]
    by_cases h:x∈Set.pi univ R <;> simp [h]
  simp_rw [hFof]
  rw [←ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hF0),
    integral_fintype_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg]
  · apply prod_congr rfl;intro i _
    unfold coordMeasure
    rw [withDensity_apply _ (hR i),←lintegral_indicator (hR i)]
    have he (x:ℝ):(R i).indicator (fun x=>ENNReal.ofReal (D i x)) x=ENNReal.ofReal ((R i).indicator (D i) x):=by
      by_cases h:x∈R i <;> simp [h]
    change ENNReal.ofReal (∫ x,(R i).indicator (D i) x)=∫⁻ x,(R i).indicator (fun x=>ENNReal.ofReal (D i x)) x
    simp_rw [he]
    rw [←ofReal_integral_eq_lintegral_ofReal (hDint i) (Eventually.of_forall fun x=>indicator_nonneg (fun _ _=>hDpos i _) _)]
  · exact fun i _=>integral_nonneg (fun x=>indicator_nonneg (fun _ _=>hDpos i _) _)

lemma physicalMeasure_prob {d:ℕ} (C:BoxChain d) (l:ℝ):IsProbabilityMeasure (physicalMeasure C l):=by
  letI (i:Fin d):IsProbabilityMeasure (coordMeasure (C.s i) (C.r i l)):=coordMeasure_prob (C.hs_pos i) (C.hr_pos i l)
  rw [physicalMeasure_eq_pi]
  infer_instance

def mixtureMeasure (p:ℝ):Measure ℝ:=
  ENNReal.ofReal (1-p) • Measure.dirac 0+ENNReal.ofReal p • expMeasure

lemma mixture_prob {p:ℝ} (hp0:0≤p) (hp1:p≤1):IsProbabilityMeasure (mixtureMeasure p):=by
  letI:=expMeasure_prob
  constructor
  unfold mixtureMeasure
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),measure_univ]
  simp only [smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0];simp

def productLoss {d:ℕ} (C:BoxChain d) (l:ℝ) (x:Fin d→ℝ):Fin d→ℝ:=
  fun i=>coordLoss (C.s i) (C.r i l) (x i)

theorem actual_product_loss_law {d:ℕ} (C:BoxChain d) (l:ℝ):
    Measure.map (productLoss C l) (physicalMeasure C l)=
      Measure.pi (fun i=>mixtureMeasure (pFun (C.s i) (C.r i l))):=by
  letI (i:Fin d):IsProbabilityMeasure (coordMeasure (C.s i) (C.r i l)):=coordMeasure_prob (C.hs_pos i) (C.hr_pos i l)
  letI (i:Fin d):IsProbabilityMeasure (mixtureMeasure (pFun (C.s i) (C.r i l))):=
    mixture_prob (pFun_pos (C.hs_pos i) (C.hr_pos i l)).le (pFun_le_one (C.hs_pos i))
  rw [physicalMeasure_eq_pi]
  have H (i:Fin d):MeasurePreserving (coordLoss (C.s i) (C.r i l))
      (coordMeasure (C.s i) (C.r i l)) (mixtureMeasure (pFun (C.s i) (C.r i l))):=
    ⟨coordLoss_measurable _ _,coordLoss_map (C.hs_pos i) (C.hr_pos i l)⟩
  exact (measurePreserving_pi _ _ H).map_eq

lemma physicalMeasure_avg_positive {d:ℕ} (C:BoxChain d) (l:ℝ):
    ∀ᵐ x ∂physicalMeasure C l,0<avgFun C l x:=by
  unfold physicalMeasure
  rw [ae_iff]
  have hS:MeasurableSet {x:Fin d→ℝ|¬0<avgFun C l x}:=by
    apply MeasurableSet.compl
    have hC:Continuous (avgFun C l):=continuous_finset_prod _ (fun i _=>(continuous_hFun _ _).comp (continuous_apply i))
    exact measurableSet_lt measurable_const hC.measurable
  rw [withDensity_apply _ hS]
  apply (setLIntegral_eq_zero_iff hS ((continuous_finset_prod _ (fun i _=>(continuous_hFun _ _).comp (continuous_apply i))).measurable.div_const _ |>.ennreal_ofReal)).mpr
  filter_upwards with x hx
  have hz:avgFun C l x=0:=le_antisymm (not_lt.mp hx) (avgFun_nonneg C l x)
  change ENNReal.ofReal (avgFun C l x/boxVol C)=0
  simp [hz]

lemma loss_sum_eq_negLogAvg {d:ℕ} (C:BoxChain d) (l:ℝ) (x:Fin d→ℝ)
    (h:0<avgFun C l x):
    negLogAvg C l x=tSum C l+∑ i,productLoss C l x i:=by
  have hm (i:Fin d):0 < mFun (C.s i) (C.r i l) (x i):=
    (mFun_pos_iff (C.hs_pos i) (C.hr_pos i l)).mpr ((avgFun_pos_iff C l x).mp h i)
  have hM:0 < mProd C l x:=prod_pos fun i _=>hm i
  unfold negLogAvg
  rw [avgFun_eq_exp_neg_tSum_mul_mProd,Real.log_mul (Real.exp_pos _).ne' hM.ne',Real.log_exp]
  unfold mProd productLoss coordLoss
  rw [Real.log_prod (s:=univ) (f:=fun i=>mFun (C.s i) (C.r i l) (x i)) (fun i _=>(hm i).ne'),sum_neg_distrib]
  ring

end
end R363
