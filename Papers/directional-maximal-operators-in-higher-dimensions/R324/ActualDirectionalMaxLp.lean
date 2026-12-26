import R324.ActualLineStrongMax
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]

def directionalPositiveAvg (R:ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (x+(R*t)•euclideanCircle z))
def directionalPositiveMax (r:I→ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun i=>directionalPositiveAvg (r i) h z x)
lemma directionalPositiveAvg_measurable (R:ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveAvg R h zx.1 zx.2):=by
  let f:(Circle×Plane)×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (h (p.1.2+annulusShift R (p.1.1,p.2)))
  have hf:Measurable f:=(hm.comp ((measurable_snd.comp measurable_fst).add
    ((annulusShift_measurable R).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).ennreal_ofReal
  exact hf.lintegral_prod_right'
lemma directionalPositiveMax_measurable (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2):=by
  unfold directionalPositiveMax
  have hS:∀S:Finset I,Measurable (fun zx:Circle×Plane=>S.sup (fun i=>directionalPositiveAvg (r i) h zx.1 zx.2)):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Circle×Plane=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>simp_rw [Finset.sup_insert];exact (directionalPositiveAvg_measurable _ hm).max ih
  exact hS Finset.univ

lemma directionalMax_chart_bound (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)
    (z:Circle)(u v:ℝ):
    directionalPositiveMax r h z (circleLineChart z (u,v))≤6*realCenteredMax (fun y=>h (circleLineChart z (y,v))) u:=by
  unfold directionalPositiveMax
  apply Finset.sup_le
  intro i hi
  unfold directionalPositiveAvg
  simp_rw [←circleLineChart_add]
  exact annularLineAvg_bound (hm.comp ((circleLineChart z).measurable.comp (measurable_id.prodMk measurable_const))) u (hr i)

theorem actual_directional_max_Lp (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤h x){M p:ℝ}(hB:∀x,h x≤M)(hp:1<p)(z:Circle):
    (∫⁻x,(directionalPositiveMax r h z x)^p)≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let A:=circleLineChart z
  let H:ℝ×ℝ→ℝ:=fun uv=>h (A uv)
  let D:ℝ×ℝ→ℝ≥0∞:=fun uv=>(directionalPositiveMax r h z (A uv))^p
  have hA:=circleLineChart_preserving z
  have hH:Measurable H:=hm.comp A.measurable
  have hD:Measurable D:=(((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk A.measurable))).pow_const p
  have hHI:Integrable H (volume.prod volume):=(hA.integrable_comp hm.aestronglyMeasurable).2 hi
  obtain ⟨hF,_⟩:=(integrable_prod_iff' hHI.aestronglyMeasurable).mp hHI
  have hPt:∀ᵐv:ℝ ∂volume,(∫⁻u,D (u,v))≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=by
    filter_upwards [hF] with v hv
    have hM:Measurable (fun u=>H (u,v)):=hH.comp (measurable_id.prodMk measurable_const)
    have hh:=realCenteredMax_strong hM hv (fun u=>hn _) (fun u=>hB _) hp
    have hPoint:∀u,D (u,v)≤(6:ℝ≥0∞)^p*(realCenteredMax (fun y=>H (y,v)) u)^p:=by
      intro u
      exact (ENNReal.rpow_le_rpow (directionalMax_chart_bound r hr hm z u v) (by linarith:0≤p)).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_const_mul _ ((realCenteredMax_measurable hM).pow_const p)]
    exact (mul_le_mul_left' hh _).trans_eq (by ring)
  have hm1:Measurable (fun x:Plane=>(directionalPositiveMax r h z x)^p):=
    ((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk measurable_id)).pow_const p
  have hm2:Measurable (fun x:Plane=>ENNReal.ofReal ((h x)^p)):=(hm.pow_const p).ennreal_ofReal
  rw [←hA.lintegral_comp hm1,←hA.lintegral_comp hm2]
  change (∫⁻uv,D uv ∂volume.prod volume)≤_* (∫⁻uv,ENNReal.ofReal ((H uv)^p) ∂volume.prod volume)
  rw [lintegral_prod_symm _ hD.aemeasurable,lintegral_prod_symm _ ((hH.pow_const p).ennreal_ofReal).aemeasurable]
  have hMe:Measurable (fun v:ℝ=>∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=((hH.pow_const p).ennreal_ofReal).lintegral_prod_left'
  rw [←lintegral_const_mul _ hMe]
  exact lintegral_mono_ae hPt
end
end R324
