import R466.ActualProductPoissonReceiver
import R466.ActualPackingTransfer
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- The original radial integral norm/quasi-norm to its s-th power. -/
def hardyPowerIntegral (d:ℕ) (s:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ⨆ R:HardyRadius,∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^s) ∂torusMeasure d

theorem height_scaled_lower (r R:ℝ) (hr:0≤r) (hr1:r<1) (hR:0<R) (hR1:R≤1)
    (hRt:(1+r)/2≤R): (1-r)/2≤1-r/R:=by
  have h1:0≤R-r:=by linarith
  have H:((1-r)/2)*R≤(1-r)/2:=by
    have H:=mul_le_mul_of_nonneg_left hR1 (show 0≤(1-r)/2 by linarith)
    simpa using H
  have H':((1-r)/2)*R≤(1-r/R)*R:=by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
    linarith
  exact le_of_mul_le_mul_right H' hR

theorem product_poisson_real_to_ennreal {d:ℕ} (R:ℝ) (hR:0<R)
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R) (F:(Fin d→Torus1)→ℝ)
    (hF:Continuous F) (hF0:∀ ξ,0≤F ξ):
    ENNReal.ofReal (∫ ξ,(∏ j,poissonKernel R (w j) (ξ j))*F ξ ∂torusMeasure d)=
      ∫⁻ ξ,(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*ENNReal.ofReal (F ξ) ∂torusMeasure d:=by
  have hC:Continuous (fun ξ:Fin d→Torus1=>(∏ j,poissonKernel R (w j) (ξ j))*F ξ):=
    (continuous_finset_prod _ (fun j _=>(poissonKernel_continuous R hR _ (hw j)).comp (continuous_apply j))).mul hF
  rw [ofReal_integral_eq_lintegral_ofReal (continuous_torusProduct_integrable _ hC)
    (ae_of_all _ (fun ξ=>mul_nonneg (Finset.prod_nonneg (fun j _=>poissonKernel_nonneg _ hR _ (hw j) _)) (hF0 ξ)))]
  apply lintegral_congr
  intro ξ
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _=>poissonKernel_nonneg _ hR _ (hw j) _)),
    ennreal_ofReal_prod_nonneg _ (fun j=>poissonKernel_nonneg _ hR _ (hw j) _)]

theorem continuous_radial_ennreal_bound {d:ℕ} (F:(Fin d→Torus1)→ℝ) (hF:Continuous F):
    ∃ K:ℝ≥0∞,K≠∞ ∧ ∀ ξ,ENNReal.ofReal (F ξ)≤K:=by
  obtain ⟨k,hk⟩:=isCompact_univ.bddAbove_image hF.continuousOn
  refine ⟨ENNReal.ofReal k,ENNReal.ofReal_ne_top,?_⟩
  intro ξ
  exact ENNReal.ofReal_le_ofReal (hk ⟨ξ,mem_univ ξ,rfl⟩)

/-- Generic actual Poisson receiver-to-Hardy integral theorem. The only
function-specific premise is its proved positive-exponent Poisson majorant.
Works with every p>1 strong maximal power. -/
theorem hardy_embedding_from_poisson_majorant {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (a r:ℝ) (ha:0<a) (hr:1<r) (f:(Fin d→ℂ)→ℂ)
    (hRad:∀ R:HardyRadius,Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)))
    (hMajor:∀ (R:HardyRadius) (w:Fin d→ℂ), (∀ j,‖w j‖<R.val)→
      ‖f w‖^a≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^a ∂torusMeasure d):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^(a*r)))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^r*
      (ENNReal.ofReal (2^r)*(ENNReal.ofReal r*4)/ENNReal.ofReal (r-1))^d*hardyPowerIntegral d (a*r) f:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  obtain ⟨t,ht,ht1,hzt⟩:=finite_nodes_radius (fun i:↥J=>z i.val) (fun i j=>hz i.val j)
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  have hR:∀ i∈J,∀ j,‖z i j‖<R.val:=fun i hi j=>lt_of_le_of_lt (hzt ⟨i,hi⟩ j) (by change t<(1+t)/2;linarith)
  let F:(Fin d→Torus1)→ℝ:=fun ξ=>‖f (radialPoint R.val ξ)‖^a
  have hF:Continuous F:=(hRad R).norm.rpow_const (fun _=>Or.inr ha.le)
  have hF0:∀ ξ,0≤F ξ:=fun _=>Real.rpow_nonneg (norm_nonneg _) _
  let Fplus: (Fin d→Torus1)→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (F ξ)
  have hFplus:Measurable Fplus:=hF.measurable.ennreal_ofReal
  obtain ⟨B,hB,hFB⟩:=continuous_radial_ennreal_bound F hF
  let G₀:=circleStrongMax Fplus
  have hG₀:Measurable G₀:=circleStrongMax_measurable _ hFplus
  have hG₀B:∀ ξ,G₀ ξ≤B:=productBallMax_bound volume denseBallCenter denseBallRadius
    (fun i=>circle_ball_pos _ _ (denseBallRadius_pos i)) (fun i=>circle_ball_finite _ _ (denseBallRadius_pos i)) d Fplus B hFB
  let M:ℝ:=2*(2:ℝ)^N
  let A:ℝ≥0∞:=ENNReal.ofReal (2048*M)
  have hM:1≤M:=by unfold M;have H:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num);linarith
  let G:(Fin d→Torus1)→ℝ≥0∞:=fun ξ=>(A^d)^r*(G₀ ξ)^r
  have hG:Measurable G:=measurable_const.mul (hG₀.pow_const r)
  have hGfinite:∀ ξ,G ξ≠∞:=fun ξ=>ENNReal.mul_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ne_top_of_le_ne_top hB (hG₀B ξ))))
  let b:ι→ℝ:=fun i=>if i∈J then ‖f (z i)‖^(a*r) else 0
  have hb:∀ i,0≤b i:=by intro i;by_cases hi:i∈J <;> simp [b,hi,Real.rpow_nonneg]
  have hDom:∀ i ξ,ξ∈receiverRectangle N (z i) (θ i)→ENNReal.ofReal (b i)≤G ξ:=by
    intro i ξ hξ
    by_cases hi:i∈J
    · have Hy:∀ j,dist (ξ j) (θ i j)≤M*(1-‖z i j‖/R.val):=by
        intro j
        have H:dist (ξ j) (θ i j)≤(2:ℝ)^N*(1-‖z i j‖):=hξ j (mem_univ j)
        have Hh:=height_scaled_lower ‖z i j‖ R.val (norm_nonneg _) (hz i j) R.2.1 R.2.2.le
          (by change (1+‖z i j‖)/2≤(1+t)/2;linarith [hzt ⟨i,hi⟩ j])
        unfold M
        nlinarith [mul_le_mul_of_nonneg_left Hh (show 0≤2*(2:ℝ)^N by positivity)]
      have Hbase:ENNReal.ofReal (‖f (z i)‖^a)≤A^d*G₀ ξ:=by
        calc
          _≤ENNReal.ofReal (∫ ζ:Fin d→Torus1,(∏ j,poissonKernel R.val (z i j) (ζ j))*F ζ ∂torusMeasure d):=ENNReal.ofReal_le_ofReal (hMajor R (z i) (hR i hi))
          _=∫⁻ ζ:Fin d→Torus1,(∏ j,ENNReal.ofReal (poissonKernel R.val (z i j) (ζ j)))*Fplus ζ ∂torusMeasure d :=
            product_poisson_real_to_ennreal R.val R.2.1 (z i) (hR i hi) F hF hF0
          _≤_:=product_poisson_receiver d Fplus hFplus R.val R.2.1 (z i) (hR i hi) (θ i) ξ (hθ i) M hM Hy
      unfold b G
      rw [if_pos hi,Real.rpow_mul (norm_nonneg _),←ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith : 0≤r),
        ←ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0≤r)]
      exact ENNReal.rpow_le_rpow Hbase (by linarith)
    · simp [b,hi]
  have Htrans:=packing_layercake_transfer (torusMeasure d) (fun i=>ENNReal.ofReal (hardyWeight (z i)))
    (fun i=>receiverRectangle N (z i) (θ i)) P
    (packing_real_to_ennreal _ _ (fun i=>(hardyWeight_pos _ (hz i)).le) _ _ hPack) b hb G hG hGfinite hDom
  have Hsum:(∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (b i))=
      ∑ i∈J,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^(a*r)):=by
    rw [tsum_eq_sum (s:=J) (fun i hi=>by simp [b,hi])]
    exact Finset.sum_congr rfl (fun i hi=>by simp [b,hi])
  rw [Hsum] at Htrans
  have Hnorm:∫⁻ ξ,G ξ ∂torusMeasure d≤(A^d)^r*
      (ENNReal.ofReal (2^r)*(ENNReal.ofReal r*4)/ENNReal.ofReal (r-1))^d*hardyPowerIntegral d (a*r) f:=by
    unfold G
    rw [lintegral_const_mul _ (hG₀.pow_const r),mul_assoc]
    apply mul_le_mul_left'
    calc
      _≤_:=circleStrongMax_strong_bounded Fplus hFplus B hB hFB hr
      _≤_:=by
        apply mul_le_mul_left'
        unfold hardyPowerIntegral
        apply (le_iSup (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^(a*r)) ∂torusMeasure d) R).trans_eq' _
        apply lintegral_congr
        intro ξ
        unfold Fplus F
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith : 0≤r),
          ←Real.rpow_mul (norm_nonneg _)]
  exact Htrans.trans ((mul_le_mul_left' Hnorm P).trans_eq (by unfold A M;ac_rfl))

/-- Version 3's all-positive-exponent analytic embedding, from genuine receiver
packing. In particular the quasi-Banach range 0<s<1 is covered. -/
theorem hardy_analytic_embedding_from_packing {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (s:ℝ) (hs:0<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d*hardyPowerIntegral d s f:=by
  have H:=hardy_embedding_from_poisson_majorant z hz θ hθ N P hPack (s/2) 2 (by linarith) (by norm_num)
    f (fun R=>radialFunction_continuous f hf R.val R.2.1.le R.2.2)
    (fun R w hw=>actual_product_poisson_power f hf R w hw (s/2) (by linarith))
  rw [show s/2*2=s by ring] at H
  norm_num [ENNReal.rpow_natCast (n:=2)] at H ⊢
  exact H
end
end R466
