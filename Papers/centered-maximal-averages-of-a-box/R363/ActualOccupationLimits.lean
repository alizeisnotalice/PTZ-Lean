import R363.ActualOccupationPrimitive
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma negLogAvg_nonneg {d:ℕ} (C:BoxChain d) (l:ℝ) (x:Fin d→ℝ):0≤negLogAvg C l x:=by
  have hA:=avgFun_nonneg C l x
  rcases hA.eq_or_lt with hA|hA
  · simp [negLogAvg,←hA]
  · exact neg_nonneg.mpr (Real.log_nonpos hA.le (avgFun_le_one C l x))

lemma testPrimitive_bounds {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x)
    {u:ℝ} (hu:0≤u):0≤testPrimitive g u ∧ testPrimitive g u≤∫ x in Ioi 0,g x:=by
  have hi:Integrable g volume:=hg.integrable_of_hasCompactSupport hc
  rw [testPrimitive,intervalIntegral.integral_of_le hu]
  exact ⟨setIntegral_nonneg measurableSet_Ioc (fun x _=>h0 x),
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall h0) (Eventually.of_forall (fun x hx=>hx.1))⟩

lemma occupationF_eq_actual {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (l:ℝ):
    occupationF C g l=∫ x,testPrimitive g (negLogAvg C.toChain l x) ∂physicalMeasure C.toChain l:=
  (actual_expectation C.toChain l (testPrimitive_cont hg) (testPrimitive_bounded hg hc)).symm

lemma occupationF_bounds {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g)
    (h0:∀ x,0≤g x) (l:ℝ):
    0≤occupationF C g l ∧ occupationF C g l≤∫ x in Ioi 0,g x:=by
  letI:=physicalMeasure_prob C.toChain l
  rw [occupationF_eq_actual C hg hc]
  have hB (x:Fin d→ℝ):=testPrimitive_bounds hg hc h0 (negLogAvg_nonneg C.toChain l x)
  refine ⟨integral_nonneg fun x=>(hB x).1,?_⟩
  have hI:Integrable (fun x=>testPrimitive g (negLogAvg C.toChain l x)) (physicalMeasure C.toChain l):=
    boundedMeasurable_integrable ((testPrimitive_cont hg).measurable.comp (negLogAvg_measurable C.toChain l))
      ((norm_nonneg _).trans (testPrimitive_bounded hg hc 0)) (fun x=>testPrimitive_bounded hg hc _)
  exact (integral_mono hI (integrable_const _) (fun x=>(hB x).2)).trans_eq (by simp)

lemma occupationRate_nonneg {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (h0:∀ x,0≤g x) (l:ℝ):
    0≤occupationRate C g l:=integral_nonneg (fun x=>mul_nonneg (VFun_nonneg C.toChain l x) (h0 _))

theorem occupation_continuous_inequality {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ}
    (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x):
    ∫⁻ l,ENNReal.ofReal (occupationRate C g l)≤ENNReal.ofReal (∫ x in Ioi 0,g x):=by
  have H:=actual_occupation_primitive C hg hc
  have hFull:⋃ n:ℕ,Ioc (-(n:ℝ)) (n:ℝ)=univ:=by
    ext l
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |l|
    exact ⟨n,by constructor <;> linarith [abs_le.mp (le_of_lt hn),neg_abs_le l,le_abs_self l]⟩
  have hDir:Directed (·⊆·) (fun n:ℕ=>Ioc (-(n:ℝ)) (n:ℝ)):=by
    intro m n;refine ⟨max m n,?_,?_⟩
    · exact Ioc_subset_Ioc (by exact neg_le_neg (by exact_mod_cast le_max_left m n : (m:ℝ)≤(max m n:ℕ))) (by exact_mod_cast le_max_left m n)
    · exact Ioc_subset_Ioc (by exact neg_le_neg (by exact_mod_cast le_max_right m n : (n:ℝ)≤(max m n:ℕ))) (by exact_mod_cast le_max_right m n)
  calc (∫⁻ l,ENNReal.ofReal (occupationRate C g l))=∫⁻ l in ⋃ n:ℕ,Ioc (-(n:ℝ)) (n:ℝ),ENNReal.ofReal (occupationRate C g l):=by rw [hFull,Measure.restrict_univ]
    _ = ⨆ n:ℕ,∫⁻ l in Ioc (-(n:ℝ)) (n:ℝ),ENNReal.ofReal (occupationRate C g l):=setLIntegral_iUnion_of_directed _ hDir
    _ ≤ _ := ?_
  apply iSup_le
  intro n
  have hn:-(n:ℝ)≤n:=by linarith [show (0:ℝ)≤n by positivity]
  rw [←ofReal_integral_eq_lintegral_ofReal (H.integrable (-(n:ℝ)) n).1 (Eventually.of_forall (occupationRate_nonneg C h0)),
    ←intervalIntegral.integral_of_le hn,H.increment]
  apply ENNReal.ofReal_le_ofReal
  linarith [(occupationF_bounds C hg hc h0 (n:ℝ)).2,(occupationF_bounds C hg hc h0 (-(n:ℝ))).1]

lemma testPrimitive_eventually_const {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g):
    ∃ B>0,∀ u≥B,testPrimitive g u=∫ x in Ioi 0,g x:=by
  obtain ⟨b,hb⟩:=hc.isCompact.bddAbove
  let B:=max b 1
  have hB:0<B:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B,hB,fun u hu=>?_⟩
  rw [testPrimitive,intervalIntegral.integral_of_le (hB.le.trans hu)]
  have hE:(Ioc 0 u).indicator g=(Set.Ioi (0:ℝ)).indicator g:=by
    funext x
    by_cases hx:x∈Ioc 0 u
    · simp [hx,hx.1]
    · by_cases hxp:0<x
      · have hxu:u<x:=lt_of_not_ge (fun h=>hx ⟨hxp,h⟩)
        have hs:x∉tsupport g:=fun hx=>not_lt.mpr (hb hx) ((le_max_left b 1).trans hu |>.trans_lt hxu)
        have hz:g x=0:=image_eq_zero_of_notMem_tsupport hs
        simp [hx,hxp,hz]
      · simp [hx,hxp]
  rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioi,hE]

lemma occupationF_eventually_right {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (hg:Continuous g)
    (hc:HasCompactSupport g):∀ᶠ l in atTop,occupationF C g l=∫ x in Ioi 0,g x:=by
  obtain ⟨B,hB,hconst⟩:=testPrimitive_eventually_const hg hc
  filter_upwards [(tendsto_tSum_atTop C.toChain).eventually_ge_atTop B] with l hl
  letI:=physicalMeasure_prob C.toChain l
  rw [occupationF_eq_actual C hg hc]
  have he:(fun x=>testPrimitive g (negLogAvg C.toChain l x))=ᵐ[physicalMeasure C.toChain l] fun _=>∫ x in Ioi 0,g x:=by
    filter_upwards [physicalMeasure_avg_positive C.toChain l] with x hx
    apply hconst
    have h:=Real.log_le_log hx (avgFun_le_exp_neg_tSum C.toChain l x)
    rw [Real.log_exp] at h
    unfold negLogAvg;linarith
  rw [integral_congr_ae he,integral_const]
  simp

lemma occupationF_tendsto_left {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0))
    {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g):
    Tendsto (occupationF C g) atBot (𝓝 0):=by
  have hev:∀ᶠ l in atBot,∀ i,C.r i l<C.s i:=
    eventually_all.mpr (fun i=>(shrink i).eventually (gt_mem_nhds (C.hs_pos i)))
  have hp(i:Fin d):Tendsto (fun l=>mixP C l i) atBot (𝓝 0):=by
    have h0:Tendsto (fun l=>C.r i l/C.s i) atBot (𝓝 0):=by simpa using (shrink i).div_const (C.s i)
    apply h0.congr' 
    filter_upwards [hev] with l hl
    unfold mixP pFun
    rw [min_eq_right (hl i).le,max_eq_left (hl i).le]
    -- limits agree because 0/s=0
  have ht:∀ᶠ l in atBot,tSum C.toChain l=0:=by
    filter_upwards [hev] with l hl
    unfold tSum
    apply sum_eq_zero
    intro i _
    change max 0 (logWidth C i l)=0
    exact max_eq_left ((logWidth_lt_zero_iff C i l).mpr (hl i)).le
  have hempty:expExpectation (∅:Finset (Fin d)) (testPrimitive g) 0=0:=by
    unfold expExpectation maskedSum maskLoss
    simp [testPrimitive]
  have H (J:Finset (Fin d)):Tendsto (fun l=>piWeight (mixP C l) J*expExpectation J (testPrimitive g) (tSum C.toChain l)) atBot (𝓝 0):=by
    have hW:Tendsto (fun l=>piWeight (mixP C l) J) atBot (𝓝 (piWeight (fun _=>0) J)):=by
      simp only [piWeight_eq_prod]
      apply tendsto_finset_prod
      intro i _
      by_cases hi:i∈J
      · simpa [mixFactor,hi] using hp i
      · simpa [mixFactor,hi] using (tendsto_const_nhds.sub (hp i) : Tendsto (fun l=>1-mixP C l i) atBot (𝓝 (1-0)))
    have H':Tendsto (fun l=>piWeight (mixP C l) J*expExpectation J (testPrimitive g) 0) atBot
      (𝓝 (piWeight (fun _=>0) J*expExpectation J (testPrimitive g) 0)):=hW.mul tendsto_const_nhds
    have hZ:piWeight (fun _=>0) J*expExpectation J (testPrimitive g) 0=0:=by
      by_cases hJ:J=∅
      · simp [hJ,hempty]
      · obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr hJ
        have hW0:piWeight (fun _:Fin d=>0) J=0:=by
          unfold piWeight;rw [prod_eq_zero hi (by rfl),zero_mul]
        rw [hW0,zero_mul]
    rw [hZ] at H'
    exact H'.congr' (ht.mono (fun l hl=>by dsimp only;rw [hl]))
  unfold occupationF
  simpa using tendsto_finset_sum univ (fun J _=>H J)

theorem occupation_continuous_equality {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0))
    {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x):
    ∫⁻ l,ENNReal.ofReal (occupationRate C g l)=ENNReal.ofReal (∫ x in Ioi 0,g x):=by
  apply le_antisymm (occupation_continuous_inequality C hg hc h0)
  have H:=actual_occupation_primitive C hg hc
  have hR:Tendsto (occupationF C g) atTop (𝓝 (∫ x in Ioi 0,g x)):=
    tendsto_const_nhds.congr' (occupationF_eventually_right C hg hc |>.mono (fun _ h=>h.symm))
  have hL:=occupationF_tendsto_left C shrink hg hc
  have hlim:Tendsto (fun n:ℝ=>ENNReal.ofReal (occupationF C g n-occupationF C g (-n))) atTop
      (𝓝 (ENNReal.ofReal (∫ x in Ioi 0,g x))):=by
    have ht:=hR.sub (hL.comp tendsto_neg_atTop_atBot)
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
  rw [←H.increment,intervalIntegral.integral_of_le (by linarith: -n≤n),
    ofReal_integral_eq_lintegral_ofReal (H.integrable (-n) n).1 (Eventually.of_forall (occupationRate_nonneg C h0))]
  exact setLIntegral_le_lintegral _ _

end
end R363
