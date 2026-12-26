import Directional.GenericLpDual
namespace Directional
open MeasureTheory Set Filter Real Complex Finset Metric R324
open scoped ENNReal NNReal Topology Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

theorem generic_positive_vector_dual_compact {f:I→V→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→V→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
      (∃R:ℝ,∀i x,x∉Metric.ball (0:V) R → g i x=0)→
      (∫⁻x,∑i,f i x*g i x)≤D*(∫⁻x,(genericVectorSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(genericVectorSq f x)^(p/2))≤D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=genericVectorSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤E:=genericVectorSq_le_bound hB
  have hmS:Measurable S:=genericVectorSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:V) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤D^p:=by
    intro n
    let g:I→V→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_right' (genericVectorSq_coord_bound f x i) _).trans ?_
        rw [generic_ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(genericVectorSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [genericVectorSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold genericVectorSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [generic_ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,genericVectorSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩ ⟨(n:ℝ)+1,fun i x hx=>by change x∉U n at hx; simp only [g, hx, false_and, if_false]⟩
    change (∫⁻x,∑i,f i x*g i x)≤D*(∫⁻x,(genericVectorSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let W:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (W n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone W:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [W,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [W,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,W n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:V))
      have hx:x∈U n:=by change dist x (0:V)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=W n x by unfold W;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>W k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [W,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold W
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n


/-- Genuine complex finite-vector norming by bounded measurable compact tests. -/
theorem generic_complex_vector_dual {f:I→V→ℂ}(hmf:∀i,Measurable (f i))
    {M:ℝ}(hM:0≤M)(hB:∀i x,‖f i x‖≤M){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:I→V→ℂ,(∀i,BoundedData volume (g i))→
      ENNReal.ofReal ‖∫x,∑i,f i x*conj (g i x)‖≤
      D*(∫⁻x,(∑i,ENNReal.ofReal (‖g i x‖^2))^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2))≤D^p:=by
  have h:=generic_positive_vector_dual_compact (f:=fun i x=>ENNReal.ofReal ‖f i x‖)
    (fun i=>(hmf i).norm.ennreal_ofReal) (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top
    (fun i x=>ENNReal.ofReal_le_ofReal (hB i x)) hp D
  simp_rw [genericVectorSq,←ENNReal.ofReal_pow (norm_nonneg _)] at h
  apply h
  intro u hmu hBu hSupp
  obtain ⟨B,hBt,hUB⟩:=hBu
  obtain ⟨R,hR⟩:=hSupp
  let g:I→V→ℂ:=fun i x=>complexNormPhase (f i x)*((u i x).toReal:ℂ)
  have hU:∀i x,u i x≠⊤:=fun i x=>ne_top_of_le_ne_top hBt (hUB i x)
  have hmU:∀i,Measurable (fun x=>(u i x).toReal):=fun i=>(hmu i).ennreal_toReal
  have hmG:∀i,Measurable (g i):=fun i=>(complexNormPhase_measurable.comp (hmf i)).mul
    (Complex.continuous_ofReal.measurable.comp (hmU i))
  have hGN:∀i x,‖g i x‖≤(u i x).toReal:=by
    intro i x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) ENNReal.toReal_nonneg).trans_eq (one_mul _)
  have hUi:∀i,Integrable (fun x=>(u i x).toReal):=by
    intro i
    have hBound:Integrable ((Metric.ball (0:V) R).indicator (fun _=>B.toReal)):=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    apply hBound.mono' (hmU i).aestronglyMeasurable
    filter_upwards with x
    by_cases hx:x∈Metric.ball (0:V) R
    · rw [indicator_of_mem hx,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hBt (hUB i x)
    · rw [indicator_of_notMem hx,hR i x hx,ENNReal.toReal_zero,norm_zero]
  have hgI:∀i,Integrable (g i):=fun i=>(hUi i).mono' (hmG i).aestronglyMeasurable (Eventually.of_forall (hGN i))
  have hgD:∀i,BoundedData volume (g i):=fun i=>⟨hmG i,hgI i,B.toReal,ENNReal.toReal_nonneg,
    fun x=>(hGN i x).trans (ENNReal.toReal_mono hBt (hUB i x))⟩
  have he:∀i x,f i x*conj (g i x)=((‖f i x‖*(u i x).toReal:ℝ):ℂ):=
    fun i x=>complexNorming_pair _ ENNReal.toReal_nonneg
  have hI:∀i,Integrable (fun x=>‖f i x‖*(u i x).toReal):=by
    intro i
    apply ((hUi i).const_mul M).mono' ((hmf i).norm.mul (hmU i)).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)];exact mul_le_mul_of_nonneg_right (hB i x) ENNReal.toReal_nonneg)
  have hIS:Integrable (fun x=>∑i,‖f i x‖*(u i x).toReal):=integrable_finset_sum _ (fun i _=>hI i)
  have hG:=hTest g hgD
  simp_rw [he,←Complex.ofReal_sum] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hIS (Eventually.of_forall fun x=>Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)] at hG
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_toReal (hU _ _)] at hG
  refine hG.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>?_)) (div_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))) _)
  apply ENNReal.rpow_le_rpow _ (div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num))
  apply Finset.sum_le_sum
  intro i hi
  rw [ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_toReal (hU i x)]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hGN i x)) _

end
end Directional
