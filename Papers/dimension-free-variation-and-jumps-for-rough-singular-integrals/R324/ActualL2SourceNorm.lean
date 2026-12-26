import R324.ActualInfiniteTail
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

def angularAdmissibleScale (Ω:Vec (n+2)→ℂ):Set ℝ:={A|0<A∧orliczModular (sphereLaw n) Ω A≤1}
def angularLuxemburgNorm (Ω:Vec (n+2)→ℂ):ℝ:=sInf (angularAdmissibleScale Ω)
lemma angularLuxemburgNorm_nonneg {Ω:Vec (n+2)→ℂ}(h:(angularAdmissibleScale Ω).Nonempty):
    0≤angularLuxemburgNorm Ω:=le_csInf h (fun a ha=>ha.1.le)

lemma squared_bound_of_all_positive_budgets {B E C:ℝ≥0∞}(hE:E≠⊤)(hC:C≠⊤)
    (h:∀L:ℝ,0<L→E≤ENNReal.ofReal (L^2)→B≤C*ENNReal.ofReal (L^2)):B≤C*E:=by
  let J:ℕ→ℝ:=fun m=>Real.sqrt (E.toReal+1/((m:ℝ)+1))
  have hJ:∀m,0<J m:=fun m=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀m,J m^2=E.toReal+1/((m:ℝ)+1):=fun m=>Real.sq_sqrt (by positivity)
  have hI:∀m,E≤ENNReal.ofReal (J m^2):=by
    intro m
    rw [hEq,←ENNReal.ofReal_toReal hE,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((m:ℝ)+1) by positivity))
  have hT:Tendsto (fun m=>C*ENNReal.ofReal (J m^2)) atTop (𝓝 (C*E)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun m:ℕ=>E.toReal+1/((m:ℝ)+1)) atTop (𝓝 E.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add E.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hE] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr hC)
  exact ge_of_tendsto hT (Eventually.of_forall fun m=>h (J m) (hJ m) (hI m))

lemma squared_bound_of_all_angular_scales {Ω:Vec (n+2)→ℂ}(hΩ:(angularAdmissibleScale Ω).Nonempty)
    {B C:ℝ≥0∞}(hC:C≠⊤)(h:∀A∈angularAdmissibleScale Ω,B≤C*ENNReal.ofReal (A^2)):
    B≤C*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  let t:=angularLuxemburgNorm Ω
  have ht:0≤t:=angularLuxemburgNorm_nonneg hΩ
  have hAll:∀m:ℕ,B≤C*ENNReal.ofReal ((t+1/((m:ℝ)+1))^2):=by
    intro m
    obtain ⟨A,hA,hL⟩:=exists_lt_of_csInf_lt hΩ (show sInf (angularAdmissibleScale Ω)<t+1/((m:ℝ)+1) by
      change t< t+1/((m:ℝ)+1)
      exact lt_add_of_pos_right _ (by positivity))
    exact (h A hA).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hA.1.le hL.le 2)) _)
  have hT:Tendsto (fun m:ℕ=>t+1/((m:ℝ)+1)) atTop (𝓝 t):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hT.pow 2)) (Or.inr hC)) (Eventually.of_forall hAll)

def sourceMaxC2:ℝ≥0∞:=16*planarUnitMaxBudget
def sourceVariationC2 (q:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarVariationC2 q)^2)
def sourceJumpC2:ℝ≥0∞:=ENNReal.ofReal ((16*planarJumpC2)^2)*geometricJumpFactor 1 1
lemma sourceMaxC2_finite:sourceMaxC2≠⊤:=ENNReal.mul_ne_top (by norm_num) planarUnitMaxBudget_finite
lemma sourceVariationC2_finite (q:ℝ):sourceVariationC2 q≠⊤:=ENNReal.ofReal_ne_top
lemma sourceJumpC2_finite:sourceJumpC2≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (geometricJumpFactor_ne_top (by norm_num:0<(1:ℝ)) (by norm_num:1<(2:ℝ)))

theorem actual_L2_max_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤sourceMaxC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top sourceMaxC2_finite hF.ne)
  intro A hA
  refine (actual_L2_full_max hmΩ hmf hZero hA.1 hA.2 hF).trans_eq ?_
  have h:ENNReal.ofReal ((4*A)^2)=16*ENNReal.ofReal (A^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=16),←ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ))]
    congr 1
    ring
  rw [h]
  unfold sourceMaxC2
  ring

theorem actual_L2_variation_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){q:ℝ}(hq:2<q):
    (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤
      sourceVariationC2 q*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top (sourceVariationC2_finite q) hF.ne)
  intro A hA
  have h: (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤
      (sourceVariationC2 q*ENNReal.ofReal (A^2))*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply squared_bound_of_all_positive_budgets hF.ne (ENNReal.mul_ne_top (sourceVariationC2_finite q) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_L2_tail_variation hq hmΩ hmf hZero hA.1 hL hA.2 hI).trans_eq ?_
    unfold sourceVariationC2
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    ring
  exact h.trans_eq (by ring)

theorem actual_L2_jump_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤
      sourceJumpC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top sourceJumpC2_finite hF.ne)
  intro A hA
  have h:ENNReal.ofReal (lam^2)*(∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤
      (sourceJumpC2*ENNReal.ofReal (A^2))*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply squared_bound_of_all_positive_budgets hF.ne (ENNReal.mul_ne_top sourceJumpC2_finite ENNReal.ofReal_ne_top)
    intro L hL hI
    have h:=actual_L2_tail_jump hmΩ hmf hZero hA.1 hL (show 0<lam/4 by positivity) hA.2 hI
    rw [show 4*(lam/4)=lam by ring] at h
    refine (mul_le_mul_left' h (ENNReal.ofReal (lam^2))).trans_eq ?_
    unfold sourceJumpC2
    rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:lam^2*(4*planarJumpC2*A*L/(lam/4))^2=((16*planarJumpC2)^2)*(A^2)*(L^2):=by field_simp;ring
    rw [he,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  exact h.trans_eq (by ring)

theorem actual_L2_source_principal_strong_tail {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤sourceMaxC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2)∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hΩcopy:=hΩ
  obtain ⟨A,hA⟩:=hΩ
  let L:=Real.sqrt ((∫⁻x,ENNReal.ofReal (‖f x‖^2)).toReal+1)
  have hL:0<L:=Real.sqrt_pos.mpr (by positivity)
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2):=by
    unfold L
    rw [Real.sq_sqrt (by positivity),←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨P,hP,hPae,hPB,hStrong⟩:=actual_L2_principal_value_strong hmΩ hmf hZero hA.1 hL hA.2 hI
  have hTail:=actual_L2_infinite_tail_path hmΩ hmf hZero hA.1 hL hA.2 hI
  have hPV:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)):=by
    filter_upwards [hPae,actual_signedTail_limits_ae hmΩ hmf hZero hA.1 hL hA.2 hI] with x hPx hx
    obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
    have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
      apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
      filter_upwards [principalRadiusFilter_good] with p hp
      exact angularSignedTail_sub_good hg hp.1 hp.2
    have he:P x=L0-Linf:=tendsto_nhds_unique (hPx.comp principalRadiusSequence_tendsto) (hDouble.comp principalRadiusSequence_tendsto)
    rw [he]
    apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
  refine ⟨P,hP,hPV,(lintegral_mono_ae (hPae.mono fun x hx=>principalValue_norm_le_max hx)).trans
    (actual_L2_max_Luxemburg hmΩ hmf hZero hΩcopy hF),?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η:ℝ≥0∞:=min ε 1/2
  have hMin:0 < min ε (1:ℝ≥0∞):=lt_min hε (by norm_num)
  have hε2:0<η:=ENNReal.div_pos hMin.ne' (by norm_num)
  have hε2le:η<ε:=(ENNReal.half_lt_self hMin.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).trans_le (min_le_left _ _)
  have hSmall:∀ᶠp:ℝ×ℝ in principalRadiusFilter,(∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2))≤η:=
    (ENNReal.tendsto_nhds_zero.mp hStrong) η hε2
  have hCur:=hSmall.curry
  filter_upwards [hCur,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr hr0
  let g:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>ENNReal.ofReal (‖angularTruncation Ω f r (m:ℝ) x-P x‖^2)
  have hg:∀m,Measurable (g m):=fun m=>((angularTruncation_any_measurable hmΩ hmf r m).sub hP).norm.pow_const 2 |>.ennreal_ofReal
  have hAE:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop
      (𝓝 (ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2))):=by
    filter_upwards [hTail] with x hx
    have hT: Tendsto (fun m:ℕ=>angularTruncation Ω f r (m:ℝ) x) atTop (𝓝 (actualAngularTail Ω f r x)):=
      (hx.1 r hr0).comp tendsto_natCast_atTop_atTop
    have hC:Tendsto (fun _ :ℕ=>P x) atTop (𝓝 (P x)):=tendsto_const_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hT.sub hC).norm.pow 2)
  have hFatou:(∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2))≤liminf (fun m=>∫⁻x,g m x) atTop:=by
    rw [lintegral_congr_ae (hAE.mono fun x hx=>hx.liminf_eq.symm)]
    exact lintegral_liminf_le hg
  have hSmallSeq:∀ᶠm:ℕ in atTop,(∫⁻x,g m x)≤η:=tendsto_natCast_atTop_atTop.eventually hr
  exact (hFatou.trans ((liminf_le_liminf hSmallSeq).trans_eq (liminf_const _))).trans hε2le.le
end
end R324
