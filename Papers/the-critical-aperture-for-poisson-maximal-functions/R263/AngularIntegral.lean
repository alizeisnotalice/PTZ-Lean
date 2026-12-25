import R263.AngularMap
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def tailVec {n:ℕ} (z:Space (n+1)):Space n := fun i=>z i.succ
def axis {n:ℕ} (b:ℝ):Space (n+1) := Fin.cons b (fun _=>0)

lemma radiusSq_split {n:ℕ} (z:Space (n+1)):
    R245.radiusSq z=z 0^2+radius (tailVec z)^2 := by
  rw [radius_sq]
  exact Fin.sum_univ_succ _
lemma radiusSq_axis_sub {n:ℕ} (b:ℝ) (z:Space (n+1)):
    R245.radiusSq (axis b-z)=(b-z 0)^2+radius (tailVec z)^2 := by
  rw [radiusSq_split,radius_sq]
  congr 1
  unfold R245.radiusSq tailVec axis
  simp only [Pi.sub_apply,Fin.cons_zero,Fin.cons_succ,zero_sub,neg_sq]
  rw [radius_sq]
  rfl

lemma splitMap_apply {n:ℕ} (z:Space (n+1)):
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0 z = (z 0,tailVec z) := by
  rw [MeasurableEquiv.piFinSuccAbove_apply]
  rfl

lemma integral_split_radial (n:ℕ) (K:ℝ×ℝ→ℝ≥0∞) (hK:Measurable K):
    (∫⁻ z:Space (n+2),K (z 0,radius (tailVec z))) =
      (n+1:ℕ)*ballVolume (n+1)*
        (∫⁻ v:ℝ,∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (h^n)*K (v,h)) := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2)=>ℝ) 0
  have he:MeasurePreserving e volume volume:=volume_preserving_piFinSuccAbove _ _
  have hprod: Measurable (fun z:ℝ×Space (n+1)=>K (z.1,radius z.2)) :=
    hK.comp (measurable_fst.prodMk (radius_measurable.comp measurable_snd))
  calc
    _ = ∫⁻ z:ℝ×Space (n+1),K (z.1,radius z.2) := by
      rw [he.lintegral_map_equiv (fun z=>K (z.1,radius z.2))]
      apply lintegral_congr
      intro z
      change K (z 0,radius (tailVec z))=K ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2)=>ℝ) 0 z).1,radius ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2)=>ℝ) 0 z).2))
      rw [splitMap_apply]
    _ = ∫⁻ v:ℝ,∫⁻ w:Space (n+1),K (v,radius w) := by
      change (∫⁻ z:ℝ×Space (n+1),K (z.1,radius z.2) ∂(volume:Measure ℝ).prod volume)=_
      rw [lintegral_prod _ hprod.aemeasurable]
    _ = _ := by
      have H(v:ℝ): (∫⁻ w:Space (n+1),K (v,radius w))=
        (n+1:ℕ)*ballVolume (n+1)*(∫⁻ h in Ioi (0:ℝ),ENNReal.ofReal (h^n)*K (v,h)) := by
        have hm:Measurable (fun h:ℝ=>K (v,h)):=hK.comp (measurable_const.prodMk measurable_id)
        exact radial_integral (by omega:0<n+1) _ hm
      simp_rw [H]
      exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ballVolume_ne_top _))

def angularWeight (n:ℕ) (u:ℝ):ℝ := (1-u^2)^(((n:ℝ)-1)/2)

lemma angularFactor {n:ℕ} {r u:ℝ} (hr:0<r) (hu:u∈Ioo (-1:ℝ) 1):
    ENNReal.ofReal (angularScale u) *
      (ENNReal.ofReal ((angularScale u*r)^n) * ENNReal.ofReal ((angularScale u*r)/(angularScale u)^3)) =
    ENNReal.ofReal (r^(n+1)*angularWeight n u) := by
  let c:=angularScale u
  have hc:0<c:=angularScale_pos hu
  have hcsq:c^2=1-u^2:=angularScale_sq hu
  rw [← ENNReal.ofReal_mul (pow_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul hc.le]
  congr 1
  unfold angularWeight
  rw [← hcsq,← Real.rpow_natCast c 2,← Real.rpow_mul hc.le,show ((2:ℕ):ℝ)*(((n:ℝ)-1)/2)=(n:ℝ)-1 by ring,
      Real.rpow_sub hc,Real.rpow_natCast,Real.rpow_one]
  change c*((c*r)^n*(c*r/c^3))=r^(n+1)*(c^n/c)
  rw [mul_pow,pow_succ]
  field_simp [hc.ne']
  ring

private lemma swap_integral_pair (μ ν:Measure ℝ) [SFinite μ] [SFinite ν] (F:ℝ×ℝ→ℝ≥0∞) (hf:Measurable F):
    (∫⁻ x,∫⁻ y,F (x,y) ∂ν ∂μ)=(∫⁻ y,∫⁻ x,F (x,y) ∂μ ∂ν) :=
  lintegral_lintegral_swap (μ:=μ) (ν:=ν) (f:=fun x y=>F (x,y)) hf.aemeasurable

theorem angular_integral (n:ℕ) (K:ℝ×ℝ→ℝ≥0∞) (hK:Measurable K):
    (∫⁻ v:ℝ,∫⁻ h in Ioi (0:ℝ),ENNReal.ofReal (h^n)*K (v,h)) =
      ∫⁻ r in Ioi (0:ℝ),∫⁻ u in Ioo (-1:ℝ) 1,
        ENNReal.ofReal (r^(n+1)*angularWeight n u) * K (r*u,r*angularScale u) := by
  let A:Measure ℝ:=volume.restrict (Ioi (0:ℝ))
  let B:Measure ℝ:=volume.restrict (Ioo (-1:ℝ) 1)
  have hm1:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (z.2^n)*K z) :=
    (measurable_snd.pow_const _).ennreal_ofReal.mul hK
  rw [swap_integral_pair volume A _ hm1]
  have hm2:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (z.1^n)*
      (ENNReal.ofReal (z.1/(angularScale z.2)^3)*K (angularMap z.1 z.2,z.1))) := by
    have hS:Measurable angularScale:=by unfold angularScale;fun_prop
    have hA:Measurable (fun z:ℝ×ℝ=>angularMap z.1 z.2):=
      (measurable_fst.mul measurable_snd).div (hS.comp measurable_snd)
    exact (measurable_fst.pow_const _).ennreal_ofReal.mul
      ((measurable_fst.div ((hS.comp measurable_snd).pow_const _)).ennreal_ofReal.mul
        (hK.comp (hA.prodMk measurable_fst)))
  have hrow (h:ℝ) (hh:0<h):
      (∫⁻ v,ENNReal.ofReal (h^n)*K (v,h))=
      ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (h^n)*
        (ENNReal.ofReal (h/(angularScale u)^3)*K (angularMap h u,h)) := by
    rw [angular_lintegral_change hh]
    apply setLIntegral_congr_fun measurableSet_Ioo
    exact Eventually.of_forall fun u hu=>by ac_rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun h hh=>hrow h hh)]
  rw [swap_integral_pair A B _ hm2]
  have hcol (u:ℝ) (hu:u∈Ioo (-1:ℝ) 1):
      (∫⁻ h in Ioi (0:ℝ),ENNReal.ofReal (h^n)*
        (ENNReal.ofReal (h/(angularScale u)^3)*K (angularMap h u,h))) =
      ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^(n+1)*angularWeight n u)*K (r*u,r*angularScale u) := by
    have hc:=angularScale_pos hu
    rw [positive_scale_lintegral hc]
    apply setLIntegral_congr_fun measurableSet_Ioi
    refine Eventually.of_forall fun r hr=>?_
    have H:angularMap (angularScale u*r) u=r*u := by unfold angularMap;field_simp;ring
    rw [H,show K (r*u,angularScale u*r)=K (r*u,r*angularScale u) by rw [mul_comm (angularScale u) r]]
    rw [← mul_assoc _ _ (K _),← mul_assoc,angularFactor hr hu]

  rw [setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun u hu=>hcol u hu)]
  have hmf:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (z.1^(n+1)*angularWeight n z.2)*
      K (z.1*z.2,z.1*angularScale z.2)) := by
    have hS:Measurable angularScale:=by unfold angularScale;fun_prop
    have hW:Measurable (angularWeight n):=by unfold angularWeight; fun_prop
    exact ((measurable_fst.pow_const _).mul (hW.comp measurable_snd)).ennreal_ofReal.mul
      (hK.comp ((measurable_fst.mul measurable_snd).prodMk (measurable_fst.mul (hS.comp measurable_snd))))
  exact (swap_integral_pair A B _ hmf).symm
end
end R263
