import R248.ActualBallUpperPointwise

namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem weighted_lintegral_swap {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (a:X→ℝ≥0∞) (b:Y→ℝ≥0∞) (F:X×Y→ℝ≥0∞)
    (ha:Measurable a) (hb:Measurable b) (hF:Measurable F)
    (hat:∀ x,a x≠∞) (hbt:∀ y,b y≠∞):
    (∫⁻ x,a x*(∫⁻ y,b y*F (x,y) ∂ν) ∂μ)=∫⁻ y,b y*(∫⁻ x,a x*F (x,y) ∂μ) ∂ν:=by
  have hM:Measurable (fun p:X×Y=>a p.1*(b p.2*F p)):=(ha.comp measurable_fst).mul ((hb.comp measurable_snd).mul hF)
  calc
    _=∫⁻ x,∫⁻ y,a x*(b y*F (x,y)) ∂ν ∂μ:=lintegral_congr (fun x=>(lintegral_const_mul' (a x) _ (hat x)).symm)
    _=∫⁻ y,∫⁻ x,a x*(b y*F (x,y)) ∂μ ∂ν:=lintegral_lintegral_swap hM.aemeasurable
    _=_:=by
      apply lintegral_congr
      intro y
      calc
        _=∫⁻ x,b y*(a x*F (x,y)) ∂μ:=lintegral_congr (fun x=>mul_left_comm _ _ _)
        _=_:=lintegral_const_mul' (b y) _ (hbt y)

theorem positive_outer_receiver {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (P:X→ℝ≥0∞) (a:X→ℝ≥0∞) (b:Y→ℝ≥0∞) (F:X×Y→ℝ≥0∞) (C:ℝ≥0∞)
    (ha:Measurable a) (hb:Measurable b) (hF:Measurable F)
    (hat:∀ x,a x≠∞) (hbt:∀ y,b y≠∞) (hC:C≠∞)
    (hP:∀ᵐ x∂μ,P x≤C*(a x*(∫⁻ y,b y*F (x,y) ∂ν))):
    (∫⁻ x,P x ∂μ)≤C*(∫⁻ y,b y*(∫⁻ x,a x*F (x,y) ∂μ) ∂ν):=by
  calc
    _≤∫⁻ x,C*(a x*(∫⁻ y,b y*F (x,y) ∂ν)) ∂μ:=lintegral_mono_ae hP
    _=C*(∫⁻ x,a x*(∫⁻ y,b y*F (x,y) ∂ν) ∂μ):=lintegral_const_mul' C _ hC
    _=_:=congrArg (fun t=>C*t) (weighted_lintegral_swap μ ν a b F ha hb hF hat hbt)

theorem ballPhysical_polar_integrated_bound {d:ℕ} (hd:2≤d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hI:Integrable Q) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)<r):
    ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)≤
      ENNReal.ofReal (sphereRieszConstant d)*
        (ENNReal.ofReal (1/r)*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ballAngularAbs Q s (s/r))):=by
  have hd0:0<d:=by omega
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd0
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd0).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  let C:=ENNReal.ofReal (sphereRieszConstant d)
  let U:=ENNReal.ofReal (1/r)
  let W:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  let I:=Ioc (0:ℝ) 1
  let F:=fun p:UnitSphere d×ℝ=>ENNReal.ofReal |ballAngular Q p.2 (p.2/r) p.1|
  have hW:Measurable W:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hF:Measurable F:=((ballAngular_measurable hd0 hQ).comp
    ((measurable_snd.prodMk (measurable_snd.div_const r)).prodMk measurable_fst)).abs.ennreal_ofReal
  have hPt:∀ u:UnitSphere d,W r*ENNReal.ofReal |ballPhysical Q (r • u.1)|≤
      (C*U)*(∫⁻ s in I,W s*F (u,s)):=fun u=>ballPhysical_polar_positive_bound hd hQ hI hSupp hMean hr u
  have hSwap:=weighted_lintegral_swap (sphereProb d) (volume.restrict I)
    (fun _:UnitSphere d=>(C*U)) W F measurable_const hW hF
    (fun _=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (fun _=>ENNReal.ofReal_ne_top)
  change W r*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)≤_
  calc
    _=∫⁻ u:UnitSphere d,W r*ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d:=
      (lintegral_const_mul' (W r) _ ENNReal.ofReal_ne_top).symm
    _≤∫⁻ u:UnitSphere d,(C*U)*(∫⁻ s in I,W s*F (u,s)) ∂sphereProb d:=lintegral_mono hPt
    _=∫⁻ s in I,W s*(∫⁻ u:UnitSphere d,(C*U)*F (u,s) ∂sphereProb d):=hSwap
    _=∫⁻ s in I,(C*U)*(W s*ballAngularAbs Q s (s/r)):=by
      apply lintegral_congr
      intro s
      have H:(∫⁻ u:UnitSphere d,(C*U)*F (u,s) ∂sphereProb d)=(C*U)*ballAngularAbs Q s (s/r):=
        lintegral_const_mul' (C*U) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      rw [H,mul_left_comm]
    _=_:=by
      rw [lintegral_const_mul' (C*U) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),mul_assoc]

end
end R248.Actual
