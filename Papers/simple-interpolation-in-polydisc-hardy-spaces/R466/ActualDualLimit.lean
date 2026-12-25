import R466.ActualDualData
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem eLpNorm_real_power {X:Type*} [MeasurableSpace X] (μ:Measure X) (v:X→ℂ)
    (hv:Measurable v) {p:ℝ} (hp:0<p):
    (eLpNorm v (ENNReal.ofReal p) μ).toReal=(∫ x,‖v x‖^p ∂μ)^(1/p):=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.toReal_rpow,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) (hv.norm.pow_const p).aestronglyMeasurable]
  congr 2
  apply lintegral_congr
  intro x
  rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem hardy_radial_norm_power_le {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:HardySpace d p) (R:HardyRadius):
    (∫ ξ,‖f.val (radialPoint R.val ξ)‖^p ∂torusMeasure d)^(1/p)≤‖f‖:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  rw [←eLpNorm_real_power _ _ (radialFunction_continuous f.val f.property.1 R.val R.2.1.le R.2.2).measurable hp]
  exact ENNReal.toReal_mono f.property.2.1 (radial_eLpNorm_le p f.val R)

theorem actual_finite_cauchy_holder {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (f:HardySpace d p) (R:HardyRadius)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<R.val) (a:ι→ℂ):
    ‖∑ i,a i*f.val (z i)‖≤‖f‖*
      (∫ ξ,‖finiteCauchySynthesis R.val z a ξ‖^q ∂torusMeasure d)^(1/q):=by
  let G:=finiteCauchySynthesis R.val z a
  let F:=fun ξ:Fin d→Torus1=>f.val (radialPoint R.val ξ)
  have hG:Continuous G:=finiteCauchySynthesis_continuous _ R.2.1 z hz a
  have hF:Continuous F:=radialFunction_continuous _ f.property.1 _ R.2.1.le R.2.2
  have hGmem:MemLp (fun x=>‖G x‖) (ENNReal.ofReal q) (torusMeasure d):=
    hG.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFmem:MemLp (fun x=>‖F x‖) (ENNReal.ofReal p) (torusMeasure d):=
    hF.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←actual_finite_cauchy_pair f.val f.property.1 R z hz a]
  calc
    _≤∫ ξ,‖G ξ*F ξ‖ ∂torusMeasure d:=norm_integral_le_integral_norm _
    _=∫ ξ,‖F ξ‖*‖G ξ‖ ∂torusMeasure d:=by simp [norm_mul,mul_comm]
    _≤(∫ ξ,‖F ξ‖^p ∂torusMeasure d)^(1/p)*(∫ ξ,‖G ξ‖^q ∂torusMeasure d)^(1/q):=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all _ (fun _=>norm_nonneg _)) hFmem hGmem
    _≤_:=mul_le_mul_of_nonneg_right (hardy_radial_norm_power_le f R)
      (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _)

theorem finite_nodes_radius {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ)
    (hz:∀ i j,‖z i j‖<1):∃ t:ℝ,0≤t∧t<1∧∀ i j,‖z i j‖≤t:=by
  classical
  let s:Finset ℝ:=insert 0 (Finset.univ.image (fun ij:ι×Fin d=>‖z ij.1 ij.2‖))
  have hs:s.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  refine ⟨s.max' hs,Finset.le_max' s _ (Finset.mem_insert_self _ _),?_,?_⟩
  · have H:=Finset.max'_mem s hs
    rw [Finset.mem_insert,Finset.mem_image] at H
    rcases H with H|⟨⟨i,j⟩,_,H⟩
    · rw [H];norm_num
    · rw [←H];exact hz i j
  · intro i j
    exact Finset.le_max' s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))

def approachingRadius (t:ℝ) (n:ℕ):ℝ:=1-(1-t)*(1/((n:ℝ)+1))/2

theorem approachingRadius_bounds (t:ℝ) (ht:0≤t) (ht1:t<1) (n:ℕ):
    0<approachingRadius t n ∧ approachingRadius t n<1 ∧ (1+t)/2≤approachingRadius t n := by
  have H:0<1/((n:ℝ)+1):=one_div_pos.mpr (by positivity)
  have H':1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : 0≤(n:ℝ))])
  have hL:=mul_le_mul_of_nonneg_left H' (show 0≤1-t by linarith)
  have hP:=mul_pos (show 0<1-t by linarith) H
  unfold approachingRadius
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem approachingRadius_tendsto (t:ℝ):Tendsto (approachingRadius t) atTop (nhds 1):=by
  have H:=((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1-t)).div_const 2).const_sub 1
  change Tendsto (fun n:ℕ=>1-(1-t)*(1/((n:ℝ)+1))/2) atTop (nhds 1)
  simpa [one_div] using H

theorem finiteCauchy_radius_continuousAt {ι:Type u} [Fintype ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (ξ:Fin d→Torus1) (t:ℝ) (ht:0≤t) (ht1:t<1)
    (hz:∀ i j,‖z i j‖≤t):
    ContinuousAt (fun r:ℝ=>finiteCauchySynthesis r z a ξ) 1:=by
  have H:ContinuousOn (fun r:ℝ=>finiteCauchySynthesis r z a ξ) (Ioi t):=by
    apply continuousOn_finset_sum
    intro i hi
    apply continuousOn_const.mul
    apply continuousOn_finset_prod
    intro j hj
    unfold cauchyKernel
    apply ContinuousOn.inv₀
    · exact continuousOn_const.sub ((continuousOn_const.div Complex.continuous_ofReal.continuousOn
        (fun r hr=>Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht hr)))).mul continuousOn_const)
    · intro r hr
      exact cauchyKernel_den_ne_zero r (lt_of_le_of_lt ht hr) _ (lt_of_le_of_lt (hz i j) hr) _
  exact H.continuousAt (Ioi_mem_nhds ht1)

theorem finiteCauchy_norm_uniform {ι:Type u} [Fintype ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (ξ:Fin d→Torus1) (t:ℝ) (ht:0≤t) (ht1:t<1) (hz:∀ i j,‖z i j‖≤t)
    (n:ℕ):
    ‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖≤
      (∑ i,‖a i‖)*(2/(1-t))^d:=by
  let R:=approachingRadius t n
  obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
  have htR:t<R:=by change t<approachingRadius t n; linarith
  have hC:1/(1-t/R)≤2/(1-t):=by
    have H: (1-t)/2≤1-t/R:=by
      -- multiply by R and use R≤1
      have H':R-t≥(1-t)/2:=by linarith
      have H'':((1-t)/2)*R≤(1-t)/2:=by nlinarith
      have H''':((1-t)/2)*R≤(1-t/R)*R:=by
        rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
        linarith
      exact le_of_mul_le_mul_right H''' hR
    have hP:0<1-t/R:=sub_pos.mpr ((div_lt_one hR).mpr htR)
    have hP':0<(1-t)/2:=by linarith
    have h:= (inv_le_inv₀ hP hP').mpr H
    calc
      _=(1-t/R)⁻¹:=one_div _
      _≤_:=h
      _=_:=by field_simp [show 1-t≠0 by linarith]
  unfold finiteCauchySynthesis
  calc
    _≤∑ i,‖a i*∏ j,cauchyKernel R (z i j) (ξ j)‖:=norm_sum_le _ _
    _≤∑ i,‖a i‖*(2/(1-t))^d:=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (product_cauchy_norm_bound R hR (z i) t (hz i) htR ξ).trans
        (pow_le_pow_left₀ (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_one hR).mpr htR.le))) hC _)
    _=_:=by rw [Finset.sum_mul]

/-- Genuine dominated-convergence passage to radius one for every finite synthesis. -/
theorem finiteCauchy_integral_tendsto {ι:Type u} [Fintype ι] {d:ℕ} (q:ℝ) (hq:0<q)
    (z:ι→Fin d→ℂ) (a:ι→ℂ) (t:ℝ) (ht:0≤t) (ht1:t<1) (hz:∀ i j,‖z i j‖≤t):
    Tendsto (fun n=>∫ ξ,‖finiteCauchySynthesis (approachingRadius t n) z a ξ‖^q ∂torusMeasure d)
      atTop (nhds (∫ ξ,‖finiteCauchySynthesis 1 z a ξ‖^q ∂torusMeasure d)):=by
  let K:=((∑ i,‖a i‖)*(2/(1-t))^d)^q
  apply tendsto_integral_of_dominated_convergence (fun _=>K)
  · intro n
    obtain ⟨hR,hR1,hRb⟩:=approachingRadius_bounds t ht ht1 n
    exact ((finiteCauchySynthesis_continuous _ hR z (fun i j=>lt_of_le_of_lt (hz i j) (by linarith)) a).norm.rpow_const
      (fun _=>Or.inr hq.le)).aestronglyMeasurable
  · exact integrable_const K
  · intro n
    exact ae_of_all _ (fun ξ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (finiteCauchy_norm_uniform z a ξ t ht ht1 hz n) hq.le)
  · exact ae_of_all _ (fun ξ=>
      (((finiteCauchy_radius_continuousAt z a ξ t ht ht1 hz).tendsto.comp (approachingRadius_tendsto t)).norm.rpow_const (Or.inr hq.le)))
end
end R466
