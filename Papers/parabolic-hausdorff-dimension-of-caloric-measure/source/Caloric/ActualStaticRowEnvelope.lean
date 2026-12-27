import Caloric.ActualStaticGapDensity
import Caloric.ActualSpatialCover
import Caloric.ActualHeatSemigroup
import Mathlib.Analysis.Complex.ExponentialBounds

/-! True row-density estimate from local static Gaussian contact,
actual spatial cover and normalized Euclidean heat integral. The
literal constants and the exponent 9/16 are retained. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

lemma static_poly_absorb {w v:ℝ}(hw:0≤w)(hv:0<v)(hv1:v≤1):
    (1+w)^(3/4:ℝ)≤4*exp (w^2/(16*v)) := by
  have hW:1≤1+w:=by linarith
  have h0:(1+w)^(3/4:ℝ)≤1+w:=
    (rpow_le_rpow_of_exponent_le hW (by norm_num : (3/4:ℝ)≤1)).trans_eq (rpow_one _)
  have hExp := Real.add_one_le_exp (w^2/(16*v))
  have hSq : w^2/16≤w^2/(16*v):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith [sq_nonneg (w-2)]

lemma gaussian_cover_dominate {U:Set (Spatial 1)}(hU:IsCompact U)(hUn:U.Nonempty)
    {v:ℝ}(hv:0<v)(S:Finset (Spatial 1))(hCover:∀x∈U,∃z∈S,dist x z≤√v)(y:Spatial 1):
    exp (-(infDist y U)^2/(16*v))≤2*∑c∈S,exp (-dist y c^2/(32*v)) := by
  obtain ⟨x,hx,hDist⟩:=hU.exists_infDist_eq_dist hUn y
  obtain ⟨c,hc,hxc⟩:=hCover x hx
  have hTri:dist y c≤ infDist y U+√v:=by rw [hDist];exact (dist_triangle y x c).trans (add_le_add le_rfl hxc)
  have h2:=pow_le_pow_left₀ dist_nonneg hTri 2
  have hSq:dist y c^2≤2*(infDist y U)^2+2*v:=by nlinarith [sq_sqrt hv.le,sq_nonneg (infDist y U-√v)]
  have hArg:-(infDist y U)^2/(16*v)≤ -dist y c^2/(32*v)+1/16 := by
    have hD:0<32*v:=by positivity
    have hI : -((infDist y U)^2)/(16*v)=(-2*(infDist y U)^2)/(32*v) := by field_simp [ne_of_gt hv] <;> ring
    rw [hI,show -dist y c^2/(32*v)+1/16=(-dist y c^2+2*v)/(32*v) by field_simp [ne_of_gt hv] <;> ring]
    exact (div_le_div_iff_of_pos_right hD).2 (by linarith)
  have hConst:exp (1/16:ℝ)≤2:=by
    exact (exp_le_exp.mpr (by linarith [log_two_gt_d9] : (1/16:ℝ)≤log 2)).trans_eq (exp_log (by norm_num))
  calc
    _≤ exp (-dist y c^2/(32*v)+1/16):=exp_le_exp.mpr hArg
    _≤2*exp (-dist y c^2/(32*v)):=by rw [exp_add,mul_comm];exact mul_le_mul_of_nonneg_right hConst (by positivity)
    _≤_:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun z:Spatial 1=>exp (-dist y z^2/(32*v))) (fun _ _=>exp_nonneg _) hc) (by norm_num)

lemma actual_gaussian_spatial_integral (c:Spatial 1) {v:ℝ≥0}(hv:0<v):
    (∫⁻y:Spatial 1,ENNReal.ofReal (exp (-dist y c^2/(32*(v:ℝ)))))≤ENNReal.ofReal (11*√(v:ℝ)) := by
  let t:ℝ≥0:=8*v
  have ht:0<t:=by positivity
  have hv0:0<(v:ℝ):=by exact_mod_cast hv
  let K:ℝ:=√(32*π*(v:ℝ))
  have hK:0<K:=sqrt_pos.2 (by positivity)
  have he (y:Spatial 1):exp (-dist y c^2/(32*(v:ℝ)))=K*heatKernel (y-c) (t:ℝ) := by
    unfold heatKernel K t
    rw [if_pos (by positivity : 0<((8*v:ℝ≥0):ℝ)),dist_eq_norm]
    push_cast
    have hB:0<32*π*(v:ℝ):=by positivity
    rw [show (4*π*(8*(v:ℝ)))=32*π*(v:ℝ) by ring,
      show (4*(8*(v:ℝ)))=32*(v:ℝ) by ring]
    rw [show (-(1:ℝ)/2)= -(1/2) by ring,Real.rpow_neg hB.le,←sqrt_eq_rpow]
    field_simp [ne_of_gt (sqrt_pos.2 hB)]
  simp_rw [he,ENNReal.ofReal_mul hK.le]
  have hM : Measurable (fun y:Spatial 1=>ENNReal.ofReal (heatKernel (y-c) (t:ℝ))) :=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))
  rw [lintegral_const_mul _ hM,heatKernel_translate_lintegral_one c ht,mul_one]
  apply ENNReal.ofReal_le_ofReal
  unfold K
  rw [sqrt_mul (by positivity : 0≤32*π)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : 32*π≤(11:ℝ)^2:=by nlinarith [Real.pi_lt_d20]
  exact (sqrt_le_sqrt hp).trans_eq (sqrt_sq (by norm_num))

/-- Actual source row estimate after injection/restart. Assumes only
the genuine surviving-density majorant and literal cover cardinality,
separately proved for the geometry, not the desired output bound. -/
theorem actual_static_row_from_cover {C U:Set (Spatial 1)}(hUC:U⊆C)(hU:IsCompact U)(hUn:U.Nonempty)
    {v:ℝ≥0}(hv:0<v)(hv1:v≤1) (S:Finset (Spatial 1))
    (hCover:∀x∈U,∃z∈S,dist x z≤√(v:ℝ)) (hCard:(S.card:ℝ)≤4*(v:ℝ)^(-1/16:ℝ))
    {L:ℝ}(hL:1≤L) {u:Spatial 1→ℝ≥0∞}(hu:Measurable u)
    (hSrc:∀ᵐy∂volume,u y≤ENNReal.ofReal (2^48*L^2*(1+infDist y C)^(3/4:ℝ))) :
    (∫⁻y,u y*staticGroupEnvelope U y (v:ℝ))≤ENNReal.ofReal (2^59*L^2*(v:ℝ)^(-9/16:ℝ)) := by
  have hv0:0<(v:ℝ):=by exact_mod_cast hv
  have hv1':(v:ℝ)≤1:=by exact_mod_cast hv1
  let A:ℝ:=2^48*L^2*(32/(v:ℝ))
  let F (c:Spatial 1) (y:Spatial 1):ℝ≥0∞:=ENNReal.ofReal (exp (-dist y c^2/(32*(v:ℝ))))
  have hA:0≤A:=by unfold A;positivity
  have hF(c:Spatial 1):Measurable (F c):=ENNReal.measurable_ofReal.comp (by fun_prop)
  have hDom:∀ᵐy∂volume,u y*staticGroupEnvelope U y (v:ℝ)≤
      ENNReal.ofReal A * ∑c∈S,F c y := by
    filter_upwards [hSrc] with y hy
    have hw:infDist y C≤ infDist y U:=infDist_le_infDist_of_subset hUC hUn
    have hPoly: (1+infDist y C)^(3/4:ℝ)≤4*exp ((infDist y U)^2/(16*(v:ℝ))) :=
      (rpow_le_rpow (by linarith [Metric.infDist_nonneg (x:=y) (s:=C)]) (by linarith) (by norm_num)).trans (static_poly_absorb infDist_nonneg hv0 hv1')
    unfold staticGroupEnvelope
    rw [if_pos hv0]
    apply (mul_le_mul' hy le_rfl).trans
    have hp : 0≤2^48*L^2*(1+infDist y C)^(3/4:ℝ) := mul_nonneg (by positivity) (rpow_nonneg (by linarith [Metric.infDist_nonneg (x:=y) (s:=C)]) _)
    rw [←ENNReal.ofReal_mul hp]
    have hExp : exp ((infDist y U)^2/(16*(v:ℝ)))*exp (-(infDist y U)^2/(8*(v:ℝ)))=
        exp (-(infDist y U)^2/(16*(v:ℝ))) := by rw [←exp_add];congr 1;ring
    calc
      _≤ENNReal.ofReal (2^48*L^2*4*(4/(v:ℝ))*exp (-(infDist y U)^2/(16*(v:ℝ)))) := by
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_right hPoly (by positivity :0≤2^48*L^2*(4/(v:ℝ))*exp (-(infDist y U)^2/(8*(v:ℝ))))
        rw [show 4*exp ((infDist y U)^2/(16*(v:ℝ)))*
          (2^48*L^2*(4/(v:ℝ))*exp (-(infDist y U)^2/(8*(v:ℝ))))=
          2^48*L^2*4*(4/(v:ℝ))* (exp ((infDist y U)^2/(16*(v:ℝ)))*exp (-(infDist y U)^2/(8*(v:ℝ)))) by ring,hExp] at h
        convert h using 1 <;> ring
      _≤ENNReal.ofReal (A*∑c∈S,exp (-dist y c^2/(32*(v:ℝ)))) := by
        apply ENNReal.ofReal_le_ofReal
        unfold A
        have h:=mul_le_mul_of_nonneg_left (gaussian_cover_dominate hU hUn hv0 S hCover y)
          (by positivity :0≤2^48*L^2*4*(4/(v:ℝ)))
        convert h using 1 <;> ring
      _=_ := by rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_sum_of_nonneg (fun _ _=>exp_nonneg _)]
  apply (lintegral_mono_ae hDom).trans
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun c _=>hF c)),lintegral_finsetSum]
  have hInt : (∑c∈S,∫⁻y,F c y)≤∑c∈S,ENNReal.ofReal (11*√(v:ℝ)) := by
    apply sum_le_sum
    intro c hc
    exact actual_gaussian_spatial_integral c hv
  apply (mul_le_mul' le_rfl hInt).trans
  rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  have hS:0≤√(v:ℝ):=sqrt_nonneg _
  have hM:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCard (by positivity :0≤11*√(v:ℝ))) hA
  apply hM.trans
  unfold A
  rw [sqrt_eq_rpow,div_eq_mul_inv,←rpow_neg_one (v:ℝ)]
  calc
    _= (2^48*L^2*32*4*11)*((v:ℝ)^(-1:ℝ)*(v:ℝ)^(-1/16:ℝ)*(v:ℝ)^(1/2:ℝ)) := by ring
    _≤_ := by
      rw [←rpow_add hv0,←rpow_add hv0,show (-1:ℝ)+(-1/16)+(1/2)=-9/16 by ring]
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hv0.le _)
      norm_num
      nlinarith [sq_nonneg L]
  all_goals exact fun c _=>hF c

end Caloric.Actual
