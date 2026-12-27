import Caloric.ActualKernelTVBind

/-! Coupling variation for true subprobability outputs whose finite
exit carriers may differ. No mass-one or artificial finite-time
extension assumption is needed. -/
noncomputable section
open scoped ENNReal
namespace Caloric.Actual
open Set Filter MeasureTheory

variable {X Y Z:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableSpace Z]

theorem actual_partial_coupled_output_tv (P:Measure X)[IsFiniteMeasure P]
    {U V D:Set X}(hU:MeasurableSet U)(hV:MeasurableSet V)(hD:MeasurableSet D)
    {f g:X→Y}(hf:Measurable f)(hg:Measurable g)
    (hAgree:∀ᵐx∂P.restrict Dᶜ,(x∈U↔x∈V)∧(x∈U→f x=g x)):
    signedMeasureTV (Measure.map f (P.restrict U)) (Measure.map g (P.restrict V))≤2*P D:=by
  let A:=Measure.map f (P.restrict (U∩D))
  let B:=Measure.map g (P.restrict (V∩D))
  let C:=Measure.map f (P.restrict (U∩Dᶜ))
  have hSet:(U∩Dᶜ)=ᵐ[P] (V∩Dᶜ):=by
    have h:∀ᵐx∂P,x∈Dᶜ→((x∈U↔x∈V)∧(x∈U→f x=g x)):=
      (ae_restrict_iff' hD.compl).mp hAgree
    filter_upwards [h] with x hx
    by_cases hd:x∈Dᶜ
    · simp [hd,(hx hd).1]
    · simp [hd]
  have hFn:f=ᵐ[P.restrict (U∩Dᶜ)]g:=by
    have h0:∀ᵐx∂P,x∈Dᶜ→((x∈U↔x∈V)∧(x∈U→f x=g x)):=(ae_restrict_iff' hD.compl).mp hAgree
    apply (ae_restrict_iff' (hU.inter hD.compl)).mpr
    exact h0.mono (fun x hx hu=>(hx hu.2).2 hu.1)
  have hC:C=Measure.map g (P.restrict (V∩Dᶜ)):=by
    unfold C
    rw [Measure.map_congr hFn,Measure.restrict_congr_set hSet]
  have hSplit (S:Set X)(hS:MeasurableSet S):P.restrict S=P.restrict (S∩Dᶜ)+P.restrict (S∩D):=by
    have H:=Measure.restrict_add_restrict_compl (μ:=P.restrict S) hD
    rw [Measure.restrict_restrict hD,Measure.restrict_restrict hD.compl,inter_comm D S,inter_comm Dᶜ S,add_comm] at H
    exact H.symm
  have he₁:Measure.map f (P.restrict U)=C+A:=by rw [hSplit U hU,Measure.map_add _ _ hf]
  have he₂:Measure.map g (P.restrict V)=C+B:=by rw [hSplit V hV,Measure.map_add _ _ hg,hC]
  apply (actual_common_part_tv_bound he₁ he₂).trans
  have ha:A univ≤P D:=by
    unfold A;rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact measure_mono inter_subset_right
  have hb:B univ≤P D:=by
    unfold B;rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact measure_mono inter_subset_right
  rw [two_mul]
  exact add_le_add ha hb

lemma actual_signed_tv_map_contract (μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    {f:Y→Z}(hf:Measurable f):signedMeasureTV (Measure.map f μ) (Measure.map f ν)≤signedMeasureTV μ ν:=by
  obtain ⟨hμ,hν⟩:=genuine_common_part_decomposition μ ν
  have he₁:Measure.map f μ=Measure.map f (commonCouplingPart μ ν)+Measure.map f (μ-ν):=by
    calc
      _=Measure.map f (commonCouplingPart μ ν+(μ-ν)):=congrArg (Measure.map f) hμ.symm
      _=_:=Measure.map_add _ _ hf
  have he₂:Measure.map f ν=Measure.map f (commonCouplingPart μ ν)+Measure.map f (ν-μ):=by
    calc
      _=Measure.map f (commonCouplingPart μ ν+(ν-μ)):=congrArg (Measure.map f) hν.symm
      _=_:=Measure.map_add _ _ hf
  apply (actual_common_part_tv_bound he₁ he₂).trans_eq
  rw [Measure.map_apply hf MeasurableSet.univ,Measure.map_apply hf MeasurableSet.univ,
    preimage_univ,actual_signed_tv_residual]

end Caloric.Actual
