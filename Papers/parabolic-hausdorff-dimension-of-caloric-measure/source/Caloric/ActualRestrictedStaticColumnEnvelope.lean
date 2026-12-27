import Caloric.ActualRestrictedGroupGeometry
import Caloric.ActualStaticColumnEnvelope

/-! True selected physical compact group column bounds from parent
cover centers and subset-specific distances; no added mass for
inactive labels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

theorem actual_restricted_small_static_column {k:ℕ}{E:Type*}[Fintype E]{ρ D r:ℝ}(G:ActualRestrictedGroups k ρ E)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSep:2*ρ≤(1/2:ℝ)^18)
    (hD:0<D)(hD1:D≤1)(hr:0<r)(hr1:r≤1)(x:Spatial 1):
    (∑e:E,∫⁻y,heatWeight (y-x) D*staticGroupEnvelope (G.group e) y r)≤
      ENNReal.ofReal (2^12*D^(-1/2:ℝ)*r^(-9/16:ℝ)) := by
  classical
  let U:=G.group
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  choose S hSub hSn hCard hCov using fun e=>G.selected_sqrt_cover hk hρ hSmall hr hr1 e
  let F(c y:Spatial 1):ℝ≥0∞:=heatWeight (y-x) D*ENNReal.ofReal (exp (-‖y-c‖^2/(16*r)))
  let A:ℝ:=8/r
  have hA:0≤A := by unfold A;positivity
  have hF(c:Spatial 1):Measurable (F c):=by
    have h1:Measurable (fun y:Spatial 1=>ENNReal.ofReal (heatKernel (y-x) D)):=
      ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))
    have h2:Measurable (fun y:Spatial 1=>ENNReal.ofReal (exp (-‖y-c‖^2/(16*r)))):=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    exact h1.mul h2
  have hDom(e:E):∀ᵐy∂volume,heatWeight (y-x) D*staticGroupEnvelope (U e) y r≤
      ENNReal.ofReal A*∑c∈S e,F c y := by
    refine Filter.Eventually.of_forall fun y=>?_
    have h0:=gaussian_cover_dominate_short (G.compact e)
      (G.nonempty e) hr (S e) (hCov e) y
    unfold staticGroupEnvelope
    rw [if_pos hr]
    have h0':ENNReal.ofReal (4/r*exp (-(infDist y (U e))^2/(8*r)))≤
        ENNReal.ofReal A*∑c∈S e,ENNReal.ofReal (exp (-‖y-c‖^2/(16*r))) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun c _=>exp_nonneg _),←ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      unfold A
      simp_rw [←dist_eq_norm]
      have h :=mul_le_mul_of_nonneg_left h0 (by positivity :0≤4/r)
      convert h using 1 <;> ring
    apply (mul_le_mul' le_rfl h0').trans_eq
    unfold F
    rw [←Finset.mul_sum]
    ac_rfl
  apply (static_group_weighted_sum_bound S (ENNReal.ofReal A) hF hDom).trans
  have hInt(c:Spatial 1): (∫⁻y,F c y)=ENNReal.ofReal (4*√(π*r)*heatKernel (c-x) (D+4*r)) :=
    actual_free_static_convolution x c hD hr
  simp_rw [hInt]
  let H(c:Spatial 1):ℝ:=heatKernel (c-x) (D+4*r)
  have hH(c:Spatial 1):0≤H c:=heatKernel_nonneg _ _
  have hAll (z:(Fin k→Bool)→Spatial 1)(hz:∀e,z e∈actualSpatialGroup ρ e):
      (∑e,H (z e))≤4*D^(-1/2:ℝ) := by
    let t:ℝ≥0:=⟨D+4*r,by positivity⟩
    have he(c:Spatial 1):H c=releaseGaussian (D+4*r) (c 0-x 0) := by
      unfold H
      rw [actual_heat_scalar_eq x c (by positivity :0<D+4*r),
        show x 0-c 0= -(c 0-x 0) by ring,releaseGaussian_symm]
    simp_rw [he]
    exact actual_cantor_gaussian_small hρ hρ3 hSep hk (fun e=>z e 0)
      (fun e=>(actualSpatialGroup_coordinate e).mp (hz e)) (x 0) hD hD1 (t:=t) (by change D≤D+4*r;linarith)
  have hCount(z:E→Spatial 1)(hz:∀e,z e∈S e):(∑e,H (z e))≤4*D^(-1/2:ℝ):=
    G.selected_parent_sum_bound H hH hAll z (fun e=>hSub e (hz e))
  have hCount' :=actual_finite_group_sum_from_choice_bound S hSn (4*r^(-1/16:ℝ)) (4*D^(-1/2:ℝ))
    (by positivity) hCard H hH hCount
  change ENNReal.ofReal A* (∑e,∑c∈S e,ENNReal.ofReal (4*√(π*r)*H c))≤_
  rw [actual_ofReal_double_sum S H hH (by positivity :0≤4*√(π*r)),←ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  have hM:=mul_le_mul_of_nonneg_left hCount' (by positivity :0≤A*(4*√(π*r)))
  apply (show A*(4*√(π*r)*(∑e,∑c∈S e,H c))≤A*(4*√(π*r))*((4*r^(-1/16:ℝ))*(4*D^(-1/2:ℝ))) by
    rw [←mul_assoc]
    exact hM).trans
  unfold A
  have hp:√π≤2:= (sqrt_le_sqrt (by linarith [pi_lt_d20] : π≤4)).trans_eq (by norm_num)
  have hInv:r⁻¹=r^(-1:ℝ):=by rw [rpow_neg hr.le,rpow_one]
  rw [sqrt_mul pi_pos.le,sqrt_eq_rpow r,div_eq_mul_inv,hInv,show (8:ℝ)*r^(-1:ℝ)*(4*(√π*r^(1/2:ℝ)))*
      (4*r^(-1/16:ℝ)*(4*D^(-1/2:ℝ)))=(512*√π*D^(-1/2:ℝ))*(r^(-1:ℝ)*r^(1/2:ℝ)*r^(-1/16:ℝ)) by ring,
      ←rpow_add hr,←rpow_add hr]
  norm_num
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 512*√π≤4096) (rpow_nonneg hD.le (-(1/2))))
    (rpow_nonneg hr.le (-(9/16)))


/-- The literal long elapsed column estimate from the actual genuine
survival kernel upper bound. This separately proves the integration
and spatial sum; the genuine survival theorem is its caller. -/
theorem actual_restricted_large_static_column {k:ℕ}{E:Type*}[Fintype E]{ρ D r L:ℝ}(G:ActualRestrictedGroups k ρ E)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hD:1≤D)(hr:0<r)(hr1:r≤1)(hL:1≤L)
    (x:Spatial 1){u:Spatial 1→ℝ≥0∞}
    (hSrc:∀ᵐy∂volume,u y≤ENNReal.ofReal
      (2^30*L^2*(1+infDist y (G.carrier))^(3/4:ℝ)*D^(-5/4:ℝ)*exp (-‖y-x‖^2/(16*D)))):
    (∑e:E,∫⁻y,u y*staticGroupEnvelope (G.group e) y r)≤
      ENNReal.ofReal (2^54*L^2*D^(-19/16:ℝ)*r^(-9/16:ℝ)) := by
  classical
  let U:=G.group
  let C:=G.carrier
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hD0:0<D:=zero_lt_one.trans_le hD
  choose S hSub hSn hCard hCov using fun e=>G.selected_sqrt_cover hk hρ hSmall hr hr1 e
  let F(c y:Spatial 1):ℝ≥0∞:=ENNReal.ofReal (exp (-‖y-x‖^2/(16*D)))*
    ENNReal.ofReal (exp (-‖y-c‖^2/(32*r)))
  let A:ℝ:=2^30*L^2*D^(-5/4:ℝ)*(32/r)
  have hA:0≤A:=by unfold A;positivity
  have hF(c:Spatial 1):Measurable (F c):=by
    unfold F
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hDom(e:E):∀ᵐy∂volume,u y*staticGroupEnvelope (U e) y r≤
      ENNReal.ofReal A*∑c∈S e,F c y := by
    filter_upwards [hSrc] with y hy
    have hUC:U e⊆C:=G.group_subset_carrier e
    have hδ:0 ≤ infDist y C:=infDist_nonneg
    have hδU:0 ≤ infDist y (U e):=infDist_nonneg
    have hW:infDist y C≤ infDist y (U e):=infDist_le_infDist_of_subset hUC (G.nonempty e)
    have hPoly:(1+infDist y C)^(3/4:ℝ)≤4*exp ((infDist y (U e))^2/(16*r)) :=
      (rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans
        (static_poly_absorb infDist_nonneg hr hr1)
    have hG:=gaussian_cover_dominate (G.compact e)
      (G.nonempty e) hr (S e) (hCov e) y
    unfold staticGroupEnvelope;rw [if_pos hr]
    apply (mul_le_mul' hy le_rfl).trans
    rw [←ENNReal.ofReal_mul (by positivity)]
    have hExp:exp ((infDist y (U e))^2/(16*r))*exp (-(infDist y (U e))^2/(8*r))=
        exp (-(infDist y (U e))^2/(16*r)) := by rw [←exp_add];congr 1;ring
    calc
      _≤ENNReal.ofReal (2^30*L^2*D^(-5/4:ℝ)*(16/r)*exp (-‖y-x‖^2/(16*D))*
          exp (-(infDist y (U e))^2/(16*r))) := by
        apply ENNReal.ofReal_le_ofReal
        have h:=mul_le_mul_of_nonneg_right hPoly (by positivity :
          0≤2^30*L^2*D^(-5/4:ℝ)*exp (-‖y-x‖^2/(16*D))*(4/r)*exp (-(infDist y (U e))^2/(8*r)))
        have he:4*exp ((infDist y (U e))^2/(16*r))*
            (2^30*L^2*D^(-5/4:ℝ)*exp (-‖y-x‖^2/(16*D))*(4/r)*exp (-(infDist y (U e))^2/(8*r)))=
            2^30*L^2*D^(-5/4:ℝ)*(16/r)*exp (-‖y-x‖^2/(16*D))*
              (exp ((infDist y (U e))^2/(16*r))*exp (-(infDist y (U e))^2/(8*r))) := by ring
        rw [he,hExp] at h
        convert h using 1 <;> ring
      _≤ENNReal.ofReal (A*exp (-‖y-x‖^2/(16*D))*(∑c∈S e,exp (-‖y-c‖^2/(32*r)))) := by
        apply ENNReal.ofReal_le_ofReal
        have h :=mul_le_mul_of_nonneg_left hG (by positivity :
          0≤2^30*L^2*D^(-5/4:ℝ)*(16/r)*exp (-‖y-x‖^2/(16*D)))
        unfold A
        simp_rw [dist_eq_norm] at h
        convert h using 1 <;> ring
      _=_ := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hA,ENNReal.ofReal_sum_of_nonneg (fun c _=>exp_nonneg _)]
        unfold F;rw [←Finset.mul_sum];ac_rfl
  apply (static_group_weighted_sum_bound S (ENNReal.ofReal A) hF hDom).trans
  let H (c:Spatial 1):ℝ:=exp (-‖x-c‖^2/(48*D))
  have hH(c:Spatial 1):0≤H c:=by unfold H;positivity
  have hInt(c:Spatial 1):(∫⁻y,F c y)≤ENNReal.ofReal (11*√r*H c):=
    actual_long_static_gaussian_product x c hD hr hr1
  have hAll(z:(Fin k→Bool)→Spatial 1)(hz:∀e,z e∈actualSpatialGroup ρ e):
      (∑e,H (z e))≤4096*D^(1/16:ℝ) := by
    have h:=actual_cantor_gaussian_large hρ hSmall hk (fun e=>z e 0)
      (fun e=>(actualSpatialGroup_coordinate e).mp (hz e)) (x 0) D hD
    refine (sum_le_sum fun e _=>?_).trans h
    unfold H
    rw [←dist_eq_norm,scalar_space_one_dist,abs_sub_comm]
    apply exp_le_exp.mpr
    have hd : |z e 0-x 0|^2/(256*D)≤|z e 0-x 0|^2/(48*D) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    simpa only [neg_div] using neg_le_neg hd
  have hCount(z:E→Spatial 1)(hz:∀e,z e∈S e):(∑e,H (z e))≤4096*D^(1/16:ℝ):=
    G.selected_parent_sum_bound H hH hAll z (fun e=>hSub e (hz e))
  have hCount':=(actual_finite_group_sum_from_choice_bound S hSn (4*r^(-1/16:ℝ)) (4096*D^(1/16:ℝ))
    (by positivity) hCard H hH hCount)
  apply (mul_le_mul' le_rfl (sum_le_sum (fun e _=>sum_le_sum fun c _=>hInt c))).trans
  rw [actual_ofReal_double_sum S H hH (by positivity :0≤11*√r),←ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  have hM:=mul_le_mul_of_nonneg_left hCount' (by positivity :0≤A*(11*√r))
  apply (show A*(11*√r*(∑e,∑c∈S e,H c))≤
      A*(11*√r)*((4*r^(-1/16:ℝ))*(4096*D^(1/16:ℝ))) by rw [←mul_assoc];exact hM).trans
  unfold A
  have hInv:r⁻¹=r^(-1:ℝ):=by rw [rpow_neg hr.le,rpow_one]
  rw [sqrt_eq_rpow r,show (32:ℝ)/r=32*r^(-1:ℝ) by rw [div_eq_mul_inv,hInv],show 2^30*L^2*D^(-5/4:ℝ)*(32*r^(-1:ℝ))*
      (11*r^(1/2:ℝ))*(4*r^(-1/16:ℝ)*(4096*D^(1/16:ℝ)))=
        (2^30*32*11*4*4096)*L^2*(D^(-5/4:ℝ)*D^(1/16:ℝ))*
          (r^(-1:ℝ)*r^(1/2:ℝ)*r^(-1/16:ℝ)) by ring,←rpow_add hD0,←rpow_add hr,←rpow_add hr]
  norm_num
  gcongr <;> norm_num [sq_nonneg] <;> positivity

end Caloric.Actual
