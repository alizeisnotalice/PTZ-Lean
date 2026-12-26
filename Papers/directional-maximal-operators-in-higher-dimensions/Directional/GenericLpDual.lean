import R324.ActualPositiveVectorDual
import R324.ActualComplexDualLp
namespace Directional
open MeasureTheory Set Filter Real Complex Finset Metric R324
open scoped ENNReal NNReal Topology Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)]
variable {I:Type*}[Fintype I]

def genericVectorSq (f:I→V→ℝ≥0∞)(x:V):ℝ≥0∞:=∑i,(f i x)^2
lemma genericVectorSq_measurable {f:I→V→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (genericVectorSq f):=
  Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ))

theorem generic_positive_dual_moment {F:V→ℝ≥0∞}(hmF:Measurable F){B:ℝ≥0∞}
    (hB:B≠⊤)(hFb:∀x,F x≤B){r:ℝ}(hr:1<r)(D:ℝ≥0∞)
    (hTest:∀(h:V→ℝ),Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^(r/(r-1))))^(1/(r/(r-1)))):
    (∫⁻x,(F x)^r)≤D^r:=by
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  let U:=fun n:ℕ=>Metric.ball (0:V) (n+1:ℝ)
  let f:=fun x=>(F x).toReal
  have hf:Measurable f:=hmF.ennreal_toReal
  have hf0:∀x,0≤f x:=fun _=>ENNReal.toReal_nonneg
  have hfB:∀x,f x≤B.toReal:=fun x=>ENNReal.toReal_mono hB (hFb x)
  have hFin:∀x,F x≠⊤:=fun x=>ne_top_of_le_ne_top hB (hFb x)
  have hAux:∀n,(∫⁻x in U n,(F x)^r)≤D^r:=by
    intro n
    let h:V→ℝ:=(U n).indicator (fun x=>f x^(r-1))
    have hm:Measurable h:=(hf.pow_const (r-1)).indicator measurableSet_ball
    have hn:∀x,0≤h x:=fun x=>by
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];positivity
      · rw [show h x=0 from indicator_of_notMem hx _]
    have hM:∀x,h x≤B.toReal^(r-1):=by
      intro x
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
      · rw [show h x=0 from indicator_of_notMem hx _];positivity
    have hi:Integrable h volume:=by
      apply (integrable_indicator_iff measurableSet_ball).2
      letI : IsFiniteMeasure (volume.restrict (U n)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
      apply (integrable_const (B.toReal^(r-1))).mono' (hf.pow_const (r-1)).aestronglyMeasurable
      exact Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
        exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
    let L:=∫⁻x in U n,(F x)^r
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=B^r*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB) measure_ball_lt_top.ne
      · unfold L
        refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hFb x) (by linarith:0≤r))).trans_eq ?_
        rw [lintegral_const,Measure.restrict_apply_univ]
    have hE1:(∫⁻x,F x*ENNReal.ofReal (h x))=L:=by
      have he:∀x,F x*ENNReal.ofReal (h x)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
          have heq:(F x)*(F x)^(r-1)=(F x)^r:=by
            calc
              _=(F x)^(1:ℝ)*(F x)^(r-1):=by rw [ENNReal.rpow_one]
              _=(F x)^(1+(r-1)):=(ENNReal.rpow_add_of_nonneg 1 (r-1) (by norm_num) (by linarith)).symm
              _=_:=by congr 1;ring
          simpa using heq
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,ENNReal.ofReal_zero,mul_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hE2:(∫⁻x,ENNReal.ofReal ((h x)^s))=L:=by
      have he:∀x,ENNReal.ofReal ((h x)^s)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,←Real.rpow_mul (hf0 x),
            show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,Real.zero_rpow hs.ne',ENNReal.ofReal_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hP:=hTest h hm hi hn ⟨_,hM⟩
    rw [hE1,show (r/(r-1))=s from rfl,hE2] at hP
    exact ennreal_power_dual_absorb hr hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let W:=fun n:ℕ=>(U n).indicator (fun x=>(F x)^r)
  have hmV:∀n,Measurable (W n):=fun n=>(hmF.pow_const r).indicator measurableSet_ball
  have hMv:Monotone W:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [W,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [W,indicator_of_notMem hx];exact bot_le
  have he:∀x,(F x)^r=⨆n,W n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:V))
      have hx:x∈U n:=by change dist x (0:V)<(n:ℝ)+1;linarith
      exact (show (F x)^r=W n x by unfold W;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>W k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [W,hx]
  simp_rw [he]
  rw [lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold W
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
lemma genericVectorSq_cauchy (f g:I→V→ℝ≥0∞)(x:V):
    (∑i,f i x*g i x)≤(genericVectorSq f x)^(1/2:ℝ)*(genericVectorSq g x)^(1/2:ℝ):=by
  letI:MeasurableSpace I:=⊤
  letI:MeasurableSingletonClass I:=⟨fun _=>by trivial⟩
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure I) Real.HolderConjugate.two_two
    (f:=fun i=>f i x) (g:=fun i=>g i x) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply,lintegral_count,tsum_fintype] at h
  simpa only [genericVectorSq,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h

lemma genericVectorSq_le_bound {f:I→V→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀i x,f i x≤B)(x:V):
    genericVectorSq f x≤(Fintype.card I:ℝ≥0∞)*B^2:=by
  unfold genericVectorSq
  exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left' (hB i x) 2)).trans_eq (by simp [nsmul_eq_mul])
lemma genericVectorSq_coord_bound (f:I→V→ℝ≥0∞)(x:V)(i:I):
    f i x≤(genericVectorSq f x)^(1/2:ℝ):=by
  have h:(f i x)^2≤genericVectorSq f x:=Finset.single_le_sum (f:=fun j=>(f j x)^2) (fun _ _=>bot_le) (Finset.mem_univ i)
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh
lemma genericVectorSq_zero {f:I→V→ℝ≥0∞}{x:V}(h:genericVectorSq f x=0)(i:I):f i x=0:=by
  have hh:=genericVectorSq_coord_bound f x i
  rw [h,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] at hh
  exact le_antisymm hh bot_le
lemma generic_ennreal_rpow_add_nonzero {a:ℝ≥0∞}(ha:a≠0)(ht:a≠⊤)(u v:ℝ):
    a^u*a^v=a^(u+v):=(ENNReal.rpow_add _ _ ha ht).symm

/-- Positive finite vector ℓ² duality on the actual Euclidean space,
using explicit bounded measurable norming tests on exhausting balls. -/
theorem generic_positive_vector_dual {f:I→V→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→V→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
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
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩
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
theorem generic_complex_scalar_dual {F:V→ℂ}(hmF:Measurable F){M:ℝ}(hMF:∀x,‖F x‖≤M)
    {p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:V→ℂ,BoundedData volume g→ENNReal.ofReal ‖∫x,F x*conj (g x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖g x‖^(p/(p-1))))^(1/(p/(p-1)))):
    (∫⁻x,ENNReal.ofReal (‖F x‖^p))≤D^p:=by
  have hM:0≤M:=(norm_nonneg (F 0)).trans (hMF 0)
  have h:=generic_positive_dual_moment (F:=fun x=>ENNReal.ofReal ‖F x‖) hmF.norm.ennreal_ofReal
    (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x=>ENNReal.ofReal_le_ofReal (hMF x)) hp D
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)]
  apply h
  intro u hmu hiu hu hBu
  let s:=p/(p-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩:=hBu
  have hN0:0≤N:=(hu 0).trans (hN 0)
  let g:V→ℂ:=fun x=>complexNormPhase (F x)*(u x:ℂ)
  have hmg:Measurable g:=(complexNormPhase_measurable.comp hmF).mul (Complex.continuous_ofReal.measurable.comp hmu)
  have hgB:∀x,‖g x‖≤u x:=by
    intro x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu x)]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) (hu x)).trans_eq (one_mul _)
  have hig:Integrable g:=hiu.mono' hmg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hG:=hTest g ⟨hmg,hig,N,hN0,fun x=>(hgB x).trans (hN x)⟩
  have hEq:∀x,F x*conj (g x)=(‖F x‖*u x:ℝ):=fun x=>complexNorming_pair _ (hu x)
  have hI:Integrable (fun x=>‖F x‖*u x):=by
    apply (hiu.const_mul M).mono' (hmF.norm.mul hmu).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu x))]
      exact mul_le_mul_of_nonneg_right (hMF x) (hu x)
  simp_rw [hEq] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>mul_nonneg (norm_nonneg _) (hu x)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>mul_nonneg (norm_nonneg _) (hu x))] at hG
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hG
  refine hG.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hgB x) hs.le))) (by positivity:0≤1/s)) _)
end
end Directional
