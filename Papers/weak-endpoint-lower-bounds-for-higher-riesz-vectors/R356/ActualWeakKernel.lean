import R356.ActualRieszKernel
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma radial_threshold_measure {d:ℕ} (hd:0<d) {A:ℝ} (hA:0≤A):
    Measure.volumeIoiPow (d-1) {r:Set.Ioi (0:ℝ)|r.1^d<A}=ENNReal.ofReal (A/d):=by
  by_cases hz:A=0
  · subst A
    have he:{r:Set.Ioi (0:ℝ)|r.1^d<(0:ℝ)}=∅:=by
      ext r; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_lt]
      exact pow_nonneg r.2.out.le _
    rw [he,measure_empty,zero_div,ENNReal.ofReal_zero]
  · have hA':0<A:=lt_of_le_of_ne hA (Ne.symm hz)
    let a:Set.Ioi (0:ℝ):=⟨A^(1/(d:ℝ)),Real.rpow_pos_of_pos hA' _⟩
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have ha:a.1^d=A:=by
      change (A^(1/(d:ℝ)))^d=A
      rw [←Real.rpow_natCast,←Real.rpow_mul hA]
      rw [one_div_mul_cancel hdR.ne',Real.rpow_one]
    have hE:{r:Set.Ioi (0:ℝ)|r.1^d<A}=Set.Iio a:=by
      ext r
      change r.1^d<A↔r.1<a.1
      rw [←ha]
      exact pow_lt_pow_iff_left₀ r.2.out.le a.2.out.le hd.ne'
    rw [hE,Measure.volumeIoiPow_apply_Iio,show d-1+1=d by omega,ha,Nat.cast_sub (by omega:1≤d)]; push_cast; ring_nf

/-- Exact polar distribution of the physical higher Riesz kernel length at
every positive level, for an arbitrary genuine homogeneous polynomial vector. -/
theorem higherKernel_level_measure {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i)) {ell:ℝ} (hell:0<ell):
    volume {x:Space d|ell<‖higherKernel k P x‖}=
      ENNReal.ofReal (R356.weakLowerBound d k/ell*
        ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d):=by
  let E:= {x:Space d|ell<‖higherKernel k P x‖}
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let eS:UnitSphere d×Set.Ioi (0:ℝ)→Space d:=fun p=>p.2.1 • p.1.1
  have hM:Measurable (higherKernel k P):=higherKernel_measurable k (fun i=>(hP i).smooth.continuous)
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hM.norm
  have hES:Measurable eS:=(continuous_subtype_val.comp continuous_snd).measurable.smul
    ((continuous_subtype_val.comp continuous_fst).measurable)
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hpre:e ⁻¹' (eS ⁻¹' E) = Subtype.val ⁻¹' E:=by
    ext x
    change eS (e x)∈E ↔ x.1∈E
    have he:eS (e x)=x.1:=congrArg Subtype.val (e.left_inv x)
    rw [he]
  have hMeasure:μ E= ((sphereSurface d).prod (Measure.volumeIoiPow (d-1))) (eS ⁻¹' E):=by
    change μ E=(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) (eS ⁻¹' E)
    rw [←hp.measure_preimage (hES hE).nullMeasurableSet,hpre,
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comap_apply]
    have he:Subtype.val '' (Subtype.val ⁻¹' E : Set ({(0:Space d)}ᶜ:Set (Space d)))=E\{0}:=by
      ext x; simp [Set.image_preimage_eq_inter_range,Set.diff_eq,Subtype.range_coe]
    haveI : Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    letI : NoAtoms μ:=by unfold μ; infer_instance
    rw [he,measure_diff_null (measure_singleton _)]
  change μ E=_
  rw [hMeasure,Measure.prod_apply (hES hE)]
  have hRad (u:UnitSphere d):(Measure.volumeIoiPow (d-1)) (Prod.mk u ⁻¹' (eS ⁻¹' E))=
      ENNReal.ofReal ((R356.kernelConst d k*‖polyVector P u.1‖/ell)/d):=by
    rw [←radial_threshold_measure hd (div_nonneg (mul_nonneg (R356.kernelConst_pos hd hk).le (norm_nonneg _)) hell.le)]
    congr 1
    ext r
    change ell<‖higherKernel k P (r.1 • u.1)‖↔r.1^d<R356.kernelConst d k*‖polyVector P u.1‖/ell
    rw [higherKernel_norm_polar hd hk hP r.2.out]
    rw [lt_div_iff₀ (pow_pos r.2.out _),lt_div_iff₀ hell,mul_comm ell]
  simp_rw [hRad]
  have hC:Continuous (fun u:UnitSphere d=>‖polyVector P u.1‖):=
    ((polyVector_continuous (fun i=>(hP i).smooth.continuous)).comp continuous_subtype_val).norm
  have hInt:Integrable (fun u:UnitSphere d=>R356.kernelConst d k*‖polyVector P u.1‖/ell/d) (sphereSurface d):=
    ((sphere_integrable_cont hC).const_mul _).div_const _ |>.div_const _
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun u=>div_nonneg (div_nonneg (mul_nonneg (R356.kernelConst_pos hd hk).le (norm_nonneg _)) hell.le) (by positivity)))]
  rw [sphereSurface_integral_eq hd]
  have hFn:(fun u:UnitSphere d=>R356.kernelConst d k*‖polyVector P u.1‖/ell/d)=
      fun u=>(R356.kernelConst d k/ell/d)*‖polyVector P u.1‖:=by funext u;ring
  rw [hFn,integral_const_mul]
  congr 1
  rw [←actual_kernel_const_area hd hk]
  ring

#print axioms higherKernel_level_measure
end
end R356.Actual
