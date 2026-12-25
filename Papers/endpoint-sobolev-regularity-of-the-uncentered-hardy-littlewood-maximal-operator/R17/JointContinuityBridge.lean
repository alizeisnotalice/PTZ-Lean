import R17.JointConcentrationData
import R17.JointGradientAE
import R17.StrongAbsoluteGradient
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

/-- First, close the actual positive gradient limit using the independent
local/tail concentration theorem and the true subsequence receiver. -/
theorem actual_joint_positive_gradient_limit (hd:2≤d){a A:ℝ}(ha:0<a)(hA:a≤A)
    (hConc:∀P:JointConcentrationData (d:=d) a A,
      Tendsto (fun n=>∫x,‖P.Hj n x-P.H x‖) atTop (𝓝 0))
    {g:X d→ℝ}{F H:X d→X d}(hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(haα:a≤α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hms:∀n,Measurable (gs n))(hNs:∀n x,0≤gs n x)
    (hFs:∀n,WeakGradient (gs n) (Fs n))(hmFs:∀n,Measurable (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (gs n)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (gs n)) (Hs n))(hmHs:∀n,Measurable (Hs n))
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hAe⟩:=actual_joint_gradient_ae_subsequence hg hm hN hF hmF (ha.trans_le haα) hαA (αs∘ns)
    (fun n=>⟨ha.trans_le (hαs (ns n)).1,(hαs (ns n)).2⟩) (hαT.comp hns)
    (gs∘ns) (Fs∘ns) (Hs∘ns) (fun n=>hgs (ns n)) (fun n=>hms (ns n)) (fun n=>hNs (ns n))
    (fun n=>hFs (ns n)) (fun n=>hmFs (ns n)) hUloc hH hmH (fun n=>hUsloc (ns n))
    (fun n=>hHs (ns n)) (fun n=>hmHs (ns n)) (hG.comp hns) (hV.comp hns)
  refine ⟨k,?_⟩
  let j:=ns∘k
  have hj:Tendsto j atTop atTop:=hns.comp hk.tendsto_atTop
  let P:JointConcentrationData (d:=d) a A:={
    α:=α,αj:=αs∘j,haα:=haα,hαA:=hαA,haj:=fun n=>(hαs (j n)).1,hAj:=fun n=>(hαs (j n)).2,
    hαT:=hαT.comp hj,
    g:=g,gj:=gs∘j,F:=F,Fj:=Fs∘j,H:=H,Hj:=Hs∘j,
    hg:=hg,hgj:=fun n=>hgs (j n),hm:=hm,hmj:=fun n=>hms (j n),
    hN:=hN,hNj:=fun n=>hNs (j n),
    hF:=hF,hFj:=fun n=>hFs (j n),hmF:=hmF,hmFj:=fun n=>hmFs (j n),
    hUloc:=hUloc,hUlocj:=fun n=>hUsloc (j n),
    hH:=hH,hHj:=fun n=>hHs (j n),hmH:=hmH,hmHj:=fun n=>hmHs (j n),
    hgT:=hG.comp hj,hFT:=hV.comp hj,hHT:=hAe}
  exact hConc P

lemma WeakGradient.congr_ae_input {u v:X d→ℝ}{F:X d→X d}(hF:WeakGradient u F)
    (hUV:u=ᵐ[(volume:Measure (X d))]v):WeakGradient v F:=by
  refine ⟨hF.1,?_⟩
  intro φ hφ hK w
  rw [←hF.2 φ hφ hK w]
  congr 1
  apply integral_congr_ae
  filter_upwards [hUV] with x hx
  rw [hx]

/-- Signed inputs, including arbitrary Lebesgue measurable representatives;
both values and gradients are cleaned only a.e., preserving actual
maximal operators pointwise by the exact all-ball equality. -/
theorem actual_joint_signed_gradient_limit (hd:2≤d){a A:ℝ}(ha:0<a)(hA:a≤A)
    (hConc:∀P:JointConcentrationData (d:=d) a A,
      Tendsto (fun n=>∫x,‖P.Hj n x-P.H x‖) atTop (𝓝 0))
    {u:X d→ℝ}{F H:X d→X d}(hu:Integrable u volume)(hF:WeakGradient u F)
    {α:ℝ}(haα:a≤α)(hαA:α≤A)(αs:ℕ→ℝ)(hαs:∀n,a≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (us:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hFs:∀n,WeakGradient (us n) (Fs n))
    (hUloc:LocallyIntegrable (actualMaxReal α (fun y=>|u y|)) volume)
    (hH:WeakGradient (actualMaxReal α (fun y=>|u y|)) H)
    (hUsloc:∀n,LocallyIntegrable (actualMaxReal (αs n) (fun y=>|us n y|)) volume)
    (hHs:∀n,WeakGradient (actualMaxReal (αs n) (fun y=>|us n y|)) (Hs n))
    (huT:Tendsto (fun n=>∫y,|us n y-u y|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖Hs n x-H x‖) atTop (𝓝 0):=by
  let v:=hu.1.mk u
  let vs:=fun n=>(hus n).1.mk (us n)
  let V:=hF.1.1.mk F
  let Vs:=fun n=>(hFs n).1.1.mk (Fs n)
  let W:=hH.1.1.mk H
  let Ws:=fun n=>(hHs n).1.1.mk (Hs n)
  have huv:u=ᵐ[(volume:Measure (X d))]v:=hu.1.ae_eq_mk
  have husv(n:ℕ):us n=ᵐ[(volume:Measure (X d))]vs n:=(hus n).1.ae_eq_mk
  have hFV:F=ᵐ[(volume:Measure (X d))]V:=hF.1.1.ae_eq_mk
  have hFsV(n:ℕ):Fs n=ᵐ[(volume:Measure (X d))]Vs n:=(hFs n).1.1.ae_eq_mk
  have hHW:H=ᵐ[(volume:Measure (X d))]W:=hH.1.1.ae_eq_mk
  have hHsW(n:ℕ):Hs n=ᵐ[(volume:Measure (X d))]Ws n:=(hHs n).1.1.ae_eq_mk
  have hv:Integrable v volume:=hu.congr huv
  have hvs(n:ℕ):Integrable (vs n) volume:=(hus n).congr (husv n)
  have hm:Measurable v:=hu.1.stronglyMeasurable_mk.measurable
  have hms(n:ℕ):Measurable (vs n):=(hus n).1.stronglyMeasurable_mk.measurable
  have hmV:Measurable V:=hF.1.1.stronglyMeasurable_mk.measurable
  have hmVs(n:ℕ):Measurable (Vs n):=(hFs n).1.1.stronglyMeasurable_mk.measurable
  have hmW:Measurable W:=hH.1.1.stronglyMeasurable_mk.measurable
  have hmWs(n:ℕ):Measurable (Ws n):=(hHs n).1.1.stronglyMeasurable_mk.measurable
  have hV:WeakGradient v V:=(hF.congr_ae_input huv).congr_ae_field hFV
  have hVs(n:ℕ):WeakGradient (vs n) (Vs n):=((hFs n).congr_ae_input (husv n)).congr_ae_field (hFsV n)
  have hM:actualMaxReal α (fun y=>|u y|)=actualMaxReal α (fun y=>|v y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all (huv.fun_comp fun z=>ENNReal.ofReal |z|) α) x)
  have hMs(n:ℕ):actualMaxReal (αs n) (fun y=>|us n y|)=actualMaxReal (αs n) (fun y=>|vs n y|):=by
    unfold actualMaxReal
    funext x
    exact congrArg ENNReal.toReal (congrFun (posMax_ae_congr_all ((husv n).fun_comp fun z=>ENNReal.ofReal |z|) (αs n)) x)
  have hvT:Tendsto (fun n=>∫y,|vs n y-v y|) atTop (𝓝 0):=huT.congr fun n=>integral_congr_ae (((husv n).sub huv).fun_comp abs)
  have hVT:Tendsto (fun n=>∫y,‖Vs n y-V y‖) atTop (𝓝 0):=hFT.congr fun n=>integral_congr_ae (((hFsV n).sub hFV).fun_comp norm)
  have hW:WeakGradient (actualMaxReal α (fun y=>|v y|)) W:=hM ▸ hH.congr_ae_field hHW
  have hWs(n:ℕ):WeakGradient (actualMaxReal (αs n) (fun y=>|vs n y|)) (Ws n):=hMs n ▸ (hHs n).congr_ae_field (hHsW n)
  have hAbsT:Tendsto (fun n=>∫y,abs (abs (vs n y)-abs (v y))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvT (fun _=>integral_nonneg fun _=>abs_nonneg _)
    intro n
    exact integral_mono ((hvs n).abs.sub hv.abs).abs ((hvs n).sub hv).abs (fun _=>abs_abs_sub_abs_le_abs_sub _ _)
  have hAbsFT:=actual_strong_abs_gradient hv hm hV hmV vs Vs hvs hms (fun n=>(hVs n).1) hmVs hvT hVT
  have Hlim:=actual_joint_positive_gradient_limit hd ha hA hConc hv.abs hm.abs (fun _=>abs_nonneg _)
    (actual_weakGradient_abs hv hm hV hmV) (signedAbsGradient_measurable hm hmV)
    haα hαA αs hαs hαT (fun n y=>|vs n y|) (fun n=>signedAbsGradient (vs n) (Vs n)) Ws
    (fun n=>(hvs n).abs) (fun n=>(hms n).abs) (fun n y=>abs_nonneg _)
    (fun n=>actual_weakGradient_abs (hvs n) (hms n) (hVs n) (hmVs n))
    (fun n=>signedAbsGradient_measurable (hms n) (hmVs n))
    (hM ▸ hUloc) hW hmW (fun n=>hMs n ▸ hUsloc n) hWs hmWs hAbsT hAbsFT
  exact Hlim.congr fun n=>integral_congr_ae (((hHsW n).sub hHW).symm.fun_comp norm)

end
end R17
