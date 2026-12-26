import R324.ActualAllPLuxemburg
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_Lp_source_principal_strong_tail {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^p))≤sourceMaxCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hΩcopy:=hΩ
  obtain ⟨A,hA⟩:=hΩ
  let L:=((∫⁻x,ENNReal.ofReal (‖f x‖^p)).toReal+1)^(1/p)
  have hL:0<L:=Real.rpow_pos_of_pos (by positivity) _
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p):=by
    unfold L
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
      Real.rpow_one,←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨P,hP,hPae,hPV⟩:=actual_Lp_principal_measurable hp hmΩ hmf hZero hA.1 hL hA.2 hI
  have hTail:=actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA.1 hL hA.2 hI
  have hMax:=actual_Lp_max_Luxemburg hp hmΩ hmf hZero hΩcopy hF
  have hB:∀ᵐx:Vec (n+2)∂volume,ENNReal.ofReal (‖P x‖^p)≤(actualFullAngularMaxSq Ω f x)^(p/2):=by
    filter_upwards [hPae] with x hx
    have h:=ENNReal.rpow_le_rpow (principalValue_norm_le_max hx) (by positivity:0≤p/2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
      show (2:ℕ)*(p/2)=p by push_cast;ring] at h
    exact h
  refine ⟨P,hP,hPV,(lintegral_mono_ae hB).trans hMax,?_⟩
  have hMfinite:(∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))<⊤:=hMax.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (sourceMaxCp_finite p)) hF) ENNReal.ofReal_lt_top)
  have hStrong:Tendsto (fun z:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p)) principalRadiusFilter (𝓝 0):=by
    haveI:(𝓝[>] (0:ℝ)).IsCountablyGenerated:=by unfold nhdsWithin;infer_instance
    haveI:(atTop:Filter ℝ).IsCountablyGenerated:=atTop_isCountablyGenerated_of_archimedean
    haveI:principalRadiusFilter.IsCountablyGenerated:=Filter.prod.isCountablyGenerated _ _
    let E:ℝ×ℝ→Vec (n+2)→ℝ≥0∞:=fun z x=>ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p)
    have hE:∀z:ℝ×ℝ,Measurable (E z):=fun z=>((angularTruncation_any_measurable hmΩ hmf z.1 z.2).sub hP).norm.pow_const p |>.ennreal_ofReal
    have hDom:∀ᶠz:ℝ×ℝ in principalRadiusFilter,∀ᵐx:Vec (n+2)∂volume,E z x≤2^p*(actualFullAngularMaxSq Ω f x)^(p/2):=by
      filter_upwards [principalRadiusFilter_good] with z hz
      filter_upwards [hB] with x hx
      have h1:‖angularTruncation Ω f z.1 z.2 x-P x‖^2≤
        2*(‖angularTruncation Ω f z.1 z.2 x‖^2+‖P x‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖angularTruncation Ω f z.1 z.2 x‖-‖P x‖)])
      have h2:ENNReal.ofReal ‖angularTruncation Ω f z.1 z.2 x-P x‖^2≤4*actualFullAngularMaxSq Ω f x:=by
        have hP':ENNReal.ofReal (‖P x‖^2)≤actualFullAngularMaxSq Ω f x:=by
          have hh:=ENNReal.rpow_le_rpow hx (by positivity:0≤2/p)
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),←Real.rpow_mul (norm_nonneg _),
            show p*(2/p)=2 by field_simp [ne_of_gt (by linarith:0<p)],Real.rpow_two,
            ←ENNReal.rpow_mul,show p/2*(2/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hh
          exact hh
        -- The real square bound, followed by the actual full maximal square.
        have hh:=ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
        have h3:ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^2)≤4*actualFullAngularMaxSq Ω f x:=
          hh.trans ((mul_le_mul_left' (add_le_add (actualFullAngularMaxSq_ge Ω f x hz.1 (hz.1.trans_le hz.2)) hP') 2).trans_eq (by ring))
        simpa [ENNReal.ofReal_pow (norm_nonneg _)] using h3
      have hh:=ENNReal.rpow_le_rpow h2 (by positivity:0≤p/2)
      rw [←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),
        ←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),show (2:ℕ)*(p/2)=p by push_cast;ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2),show (4:ℝ≥0∞)=(2:ℝ≥0∞)^2 by norm_num,
        ←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(p/2)=p by push_cast;ring] at hh
      exact hh
    have hDomFin:(∫⁻x,2^p*(actualFullAngularMaxSq Ω f x)^(p/2))≠⊤:=by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) hMfinite.ne
    have hLim:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun z=>E z x) principalRadiusFilter (𝓝 0):=by
      filter_upwards [hPae] with x hx
      have hC:Tendsto (fun _:ℝ×ℝ=>P x) principalRadiusFilter (𝓝 (P x)):=tendsto_const_nhds
      have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuous_rpow_const (by linarith:0≤p)).continuousAt.tendsto.comp ((hx.sub hC).norm))
      simpa [E,Real.zero_rpow (ne_of_gt (by linarith:0<p))] using ht
    simpa only [E,lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
      (fun x=>2^p*(actualFullAngularMaxSq Ω f x)^(p/2)) (Eventually.of_forall hE) hDom hDomFin hLim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η:ℝ≥0∞:=min ε 1/2
  have hMin:0 < min ε (1:ℝ≥0∞):=lt_min hε (by norm_num)
  have hε2:0<η:=ENNReal.div_pos hMin.ne' (by norm_num)
  have hε2le:η<ε:=(ENNReal.half_lt_self hMin.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).trans_le (min_le_left _ _)
  have hSmall:∀ᶠz:ℝ×ℝ in principalRadiusFilter,(∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p))≤η:=
    (ENNReal.tendsto_nhds_zero.mp hStrong) η hε2
  have hCur:=hSmall.curry
  filter_upwards [hCur,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr hr0
  let g:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>ENNReal.ofReal (‖angularTruncation Ω f r (m:ℝ) x-P x‖^p)
  have hg:∀m,Measurable (g m):=fun m=>((angularTruncation_any_measurable hmΩ hmf r m).sub hP).norm.pow_const p |>.ennreal_ofReal
  have hAE:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop
      (𝓝 (ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p))):=by
    filter_upwards [hTail] with x hx
    have hT:Tendsto (fun m:ℕ=>angularTruncation Ω f r (m:ℝ) x) atTop (𝓝 (actualAngularTail Ω f r x)):=
      (hx.1 r hr0).comp tendsto_natCast_atTop_atTop
    have hC:Tendsto (fun _ :ℕ=>P x) atTop (𝓝 (P x)):=tendsto_const_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const (by linarith:0≤p)).continuousAt.tendsto.comp ((hT.sub hC).norm))
  have hFatou:(∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p))≤liminf (fun m=>∫⁻x,g m x) atTop:=by
    rw [lintegral_congr_ae (hAE.mono fun x hx=>hx.liminf_eq.symm)]
    exact lintegral_liminf_le hg
  have hSmallSeq:∀ᶠm:ℕ in atTop,(∫⁻x,g m x)≤η:=tendsto_natCast_atTop_atTop.eventually hr
  exact (hFatou.trans ((liminf_le_liminf hSmallSeq).trans_eq (liminf_const _))).trans hε2le.le
end
end R324
