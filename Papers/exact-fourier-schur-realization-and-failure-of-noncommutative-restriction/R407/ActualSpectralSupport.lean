import R407.ActualTracePowerCycle
import R407.ActualStrongCFC
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
section Generic
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

lemma actual_commuting_positive_mul (A B:HOp H)(hA:0≤A)(hB:0≤B)(hAB:Commute A B):0≤A*B := by
  let Q:=cfc Real.sqrt A
  have hQ:IsSelfAdjoint Q:=cfc_predicate _ _
  have hQQ:Q*Q=A:=by
    unfold Q
    rw [←cfc_mul ..]
    have he:cfc (fun t:ℝ=>Real.sqrt t*Real.sqrt t) A=cfc (fun t:ℝ=>t) A:=
      cfc_congr (fun t ht=>Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA ht))
    rw [he,cfc_id' ℝ A (IsSelfAdjoint.of_nonneg hA)]
  have hQB:Commute Q B:=(commute_real_cfc A B (IsSelfAdjoint.of_nonneg hA) hAB.symm Real.sqrt Real.continuous_sqrt).symm
  have he:A*B=star Q*B*Q:=by
    calc
      A*B=Q*(Q*B):=by rw [←hQQ,mul_assoc]
      _=Q*(B*Q):=by rw [hQB.eq]
      _=star Q*B*Q:=by rw [hQ.star_eq,mul_assoc]
  rw [he]
  exact conjugate_nonneg hB Q

/-- Support transport by continuous functional calculus, including
nonprojection positive support carriers. -/
lemma actual_cfc_support (B Q:HOp H)(hB:IsSelfAdjoint B)(hQB:Q*B=B)
    (f:ℝ→ℝ)(hf:Continuous f)(hf0:f 0=0):
    Q*cfc f B=cfc f B := by
  have hh:(1-Q)*B=0*(1-Q):=by rw [sub_mul,one_mul,hQB,sub_self,zero_mul]
  have he:=actual_cfc_intertwine (1-Q) B 0 hB (IsSelfAdjoint.zero _) hh f hf
  rw [cfc_apply_zero,hf0,map_zero,zero_mul,sub_mul,one_mul,sub_eq_zero] at he
  exact he.symm

lemma actual_cfc_support_bound (B Q:HOp H)(hB:0≤B)(hQ:0≤Q)(hQB:Q*B=B)
    (f:ℝ→ℝ)(hf:Continuous f)(hf0:f 0=0){C:ℝ}
    (hF:∀t∈spectrum ℝ B,f t≤C):
    cfc f B≤(C:ℂ)•Q := by
  let A:=cfc f B
  have hQA:Q*A=A:=actual_cfc_support B Q (IsSelfAdjoint.of_nonneg hB) hQB f hf hf0
  have hSA:IsSelfAdjoint A:=cfc_predicate _ _
  have hComm:Commute Q A:=by
    change Q*A=A*Q
    rw [hQA]
    have he:=congrArg star hQA
    rw [StarMul.star_mul,hSA.star_eq,(IsSelfAdjoint.of_nonneg hQ).star_eq] at he
    exact he.symm
  have hb:C•(1:HOp H)-A≥0 := by
    have hc:cfc (fun _:ℝ=>C) B=(C:ℝ)•(1:HOp H):=by
      rw [cfc_const C B (IsSelfAdjoint.of_nonneg hB)]
      exact Algebra.algebraMap_eq_smul_one _
    apply sub_nonneg.mpr
    rw [←hc]
    exact (cfc_le_iff _ _ B hf.continuousOn continuous_const.continuousOn (IsSelfAdjoint.of_nonneg hB)).mpr hF
  have hComm':Commute Q (C•(1:HOp H)-A):=by
    change Q*(C•(1:HOp H)-A)=(C•(1:HOp H)-A)*Q
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hComm.eq]
  have h:=actual_commuting_positive_mul Q _ hQ hb hComm'
  rw [mul_sub,mul_smul_comm,mul_one,hQA] at h
  change 0≤(C:ℂ)•Q-A at h
  exact sub_nonneg.mp h

/-- General monotone spectral convergence from Dini on the actual
compact spectrum. -/
theorem actual_cfc_monotone_limit (B:HOp H)(hB:IsSelfAdjoint B)
    (f:ℕ→ℝ→ℝ)(g:ℝ→ℝ)(hf:∀n,Continuous (f n))(hg:Continuous g)
    (hm:∀i j,i≤j→∀t∈spectrum ℝ B,f i t≤f j t)
    (ht:∀t∈spectrum ℝ B,Tendsto (fun n=>f n t) atTop (𝓝 (g t))):
    Tendsto (fun n=>cfc (f n) B) atTop (𝓝 (cfc g B)) := by
  let F(n:ℕ):C(spectrum ℝ B,ℝ):=⟨fun t=>f n t.val,(hf n).comp continuous_subtype_val⟩
  let G:C(spectrum ℝ B,ℝ):=⟨fun t=>g t.val,hg.comp continuous_subtype_val⟩
  have hMono:Monotone F:=fun i j hij t=>hm i j hij t.val t.property
  have hPt(t:spectrum ℝ B):Tendsto (fun n=>F n t) atTop (𝓝 (G t)):=ht t.val t.property
  have hLim:=ContinuousMap.tendsto_of_monotone_of_pointwise hMono hPt
  have h:Tendsto (fun n=>cfcHom (R:=ℝ) hB (F n)) atTop (𝓝 (cfcHom (R:=ℝ) hB G)):=
    (cfcHom_continuous hB).continuousAt.tendsto.comp hLim
  have hE(n:ℕ):cfc (f n) B=cfcHom (R:=ℝ) hB (F n):=cfc_apply _ _ hB (hf n).continuousOn
  have hG:cfc g B=cfcHom (R:=ℝ) hB G:=cfc_apply _ _ hB hg.continuousOn
  simpa only [←hE,←hG] using h
end Generic

section Trace
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
lemma actual_trace_mono_order (A B:OrbitOp (Γ:=Γ) D)(h:A≤B):
    localizedTraceWeight D hD A≤localizedTraceWeight D hD B := by
  apply localizedTraceWeight_mono
  intro v
  have he:=actual_positive_quad (B-A) (sub_nonneg.mpr h) v
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at he
  exact sub_nonneg.mp he

theorem actual_trace_cfc_monotone_limit (B:OrbitOp (Γ:=Γ) D)(hB:IsSelfAdjoint B)
    (f:ℕ→ℝ→ℝ)(g:ℝ→ℝ)(hf:∀n,Continuous (f n))(hg:Continuous g)
    (hm:∀i j,i≤j→∀t∈spectrum ℝ B,f i t≤f j t)
    (ht:∀t∈spectrum ℝ B,Tendsto (fun n=>f n t) atTop (𝓝 (g t))):
    Tendsto (fun n=>localizedTraceWeight D hD (cfc (f n) B)) atTop
      (𝓝 (localizedTraceWeight D hD (cfc g B))) := by
  have hLe(n:ℕ):cfc (f n) B≤cfc g B:=by
    apply (cfc_le_iff _ _ B (hf n).continuousOn hg.continuousOn hB).mpr
    intro t ht'
    exact ge_of_tendsto (ht t ht') (eventually_ge_atTop n |>.mono (fun j hj=>hm n j hj t ht'))
  have hMono:Monotone (fun n=>localizedTraceWeight D hD (cfc (f n) B)) := by
    intro i j hij
    apply actual_trace_mono_order D hD
    exact (cfc_le_iff _ _ B (hf i).continuousOn (hf j).continuousOn hB).mpr (fun t ht'=>hm i j hij t ht')
  have hc:=actual_cfc_monotone_limit B hB f g hf hg hm ht
  have hi:localizedTraceWeight D hD (cfc g B)≤⨆n,localizedTraceWeight D hD (cfc (f n) B):=
    localizedTraceWeight_le_iSup_strong atTop D hD _ _ (fun v=>
      ((ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous.continuousAt.tendsto.comp hc))
  have he:localizedTraceWeight D hD (cfc g B)=⨆n,localizedTraceWeight D hD (cfc (f n) B):=
    le_antisymm hi (iSup_le fun n=>actual_trace_mono_order D hD _ _ (hLe n))
  rw [he]
  exact tendsto_atTop_iSup hMono

end Trace
end
end R407
