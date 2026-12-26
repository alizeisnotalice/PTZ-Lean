import R356.ActualRandomHarmonic
import R356.ActualGammaIntegral
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric ProbabilityTheory
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def gaussProjection {a d:ℕ} (I:Fin a↪Fin d) (x:Space d):Space a:=
  (WithLp.equiv 2 (Fin a→ℝ)).symm (fun i=>x (I i))

lemma gaussProjection_apply {a d:ℕ} (I:Fin a↪Fin d) (x:Space d) (i:Fin a):
    gaussProjection I x i=x (I i):=rfl
lemma gaussProjection_continuous {a d:ℕ} (I:Fin a↪Fin d):Continuous (gaussProjection I):=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin a=>ℝ)).symm.continuous.comp
    (continuous_pi (fun i=>(EuclideanSpace.proj (𝕜:=ℝ) (I i)).continuous))

lemma gaussProjection_measure {a d:ℕ} (I:Fin a↪Fin d):
    MeasurePreserving (gaussProjection I) (gaussCoeff d) (gaussCoeff a):=by
  classical
  let p:=fun i:Fin d=>i∈Set.range I
  letI:IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
  letI : Fintype (Subtype p) := Subtype.fintype p
  letI : Fintype {i:Fin d//¬p i} := Subtype.fintype _
  let μ:=fun _:Fin d=>sphereNormal
  let e:Fin a≃Subtype p:=Equiv.ofBijective (fun i=>⟨I i,Set.mem_range_self i⟩) ⟨fun x y h=>I.injective (congrArg Subtype.val h),fun x=>by obtain ⟨i,hi⟩:=x.2;exact ⟨i,Subtype.ext hi⟩⟩
  have hSplit:=measurePreserving_piEquivPiSubtypeProd μ p
  have hFst:MeasurePreserving (Prod.fst : (Subtype p→ℝ)×({i:Fin d//¬p i}→ℝ)→(Subtype p→ℝ))
      ((Measure.pi fun _:Subtype p=>sphereNormal).prod (Measure.pi fun _:{i:Fin d//¬p i}=>sphereNormal))
      (Measure.pi fun _:Subtype p=>sphereNormal):=by
    refine ⟨measurable_fst,?_⟩
    simp [Measure.map_fst_prod]
  have hE:=measurePreserving_piCongrLeft (fun _:Fin a=>sphereNormal) e.symm
  have hMap:MeasurePreserving (fun x:(Fin d→ℝ)=>fun i:Fin a=>x (I i)) (sphereNormalPi d) (sphereNormalPi a):=by
    convert hE.comp (hFst.comp hSplit) using 1
    funext x i
    simp only [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,Equiv.symm_symm,cast_eq]
    rfl
  have h1:MeasurePreserving (EuclideanSpace.measurableEquiv (Fin d)) (gaussCoeff d) (sphereNormalPi d):=gaussCoeff_coord_product d
  have h2:= (gaussCoeff_coord_product a).symm (EuclideanSpace.measurableEquiv (Fin a))
  exact h2.comp (hMap.comp h1)

lemma gaussNorm_integral_density (d:ℕ) (f:Space d→ℝ):
    (∫ x,f x ∂gaussCoeff d)=∫ x,sphereGauss d x*f x:=by
  unfold gaussCoeff
  rw [integral_withDensity_eq_integral_toReal_smul (gaussCoeff_density_measurable d).ennreal_ofReal (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change (ENNReal.ofReal (sphereGauss d x)).toReal • f x=sphereGauss d x*f x
    rw [ENNReal.toReal_ofReal (gaussCoeff_density_nonneg d x),smul_eq_mul]

lemma radial_normal_integral (m:ℕ):
    (∫ r in Ioi (0:ℝ),r^m*Real.exp (-r^2/2))=
      (1/2:ℝ)*(1/2:ℝ)^(-(((m:ℝ)+1)/2))*Real.Gamma (((m:ℝ)+1)/2):=by
  let b:=((m:ℝ)+1)/2
  have hb:0<b:=by unfold b;positivity
  have H:=integral_comp_rpow_Ioi (fun t:ℝ=>t^(b-1)*Real.exp (-t/2)) (p:=2) (by norm_num)
  have hE:(∫ r in Ioi (0:ℝ),(abs (2:ℝ)*r^((2:ℝ)-1)) •
      ((r^(2:ℝ))^(b-1)*Real.exp (-(r^(2:ℝ))/2)))=
      2*(∫ r in Ioi (0:ℝ),r^m*Real.exp (-r^2/2)):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hR:0<r:=hr
    change (abs (2:ℝ)*r^((2:ℝ)-1))*((r^(2:ℝ))^(b-1)*Real.exp (-(r^(2:ℝ))/2))=2*(r^m*Real.exp (-r^2/2))
    rw [abs_of_nonneg (by norm_num:0≤(2:ℝ)),show (2:ℝ)-1=1 by norm_num,Real.rpow_one,
      ←Real.rpow_mul hR.le]
    have hPow:r*r^(2*(b-1))=r^m:=by
      calc
        _=r^(1:ℝ)*r^(2*(b-1)):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hR,show 1+2*(b-1)=(m:ℝ) by unfold b;ring,Real.rpow_natCast]
    rw [show (r^(2:ℝ))=r^2 by norm_num]
    calc _=2*(r*r^(2*(b-1)))*Real.exp (-r^2/2):=by ring
      _=_:=by rw [hPow];ring
  -- Convert via pointwise rpow formula instead of changing the measure.
  have H' : 2*(∫ r in Ioi (0:ℝ),r^m*Real.exp (-r^2/2))=
      (1/2:ℝ)^(-b)*Real.Gamma b:=by
    rw [←hE]
    exact H.trans (by simpa [neg_mul,div_eq_mul_inv,mul_comm] using gamma_kernel_integral hb (show 0<(1/2:ℝ) by norm_num))
  dsimp only [b] at H'
  linarith

end
end R369.Actual
