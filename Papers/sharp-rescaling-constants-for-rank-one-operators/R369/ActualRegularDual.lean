import R369.ActualHulls
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

variable {ι:Type*} [Fintype ι]

def geoMass (r:ι→ℝ) (u v:ι→ℝ):ℝ:=∑ i,r i*Real.sqrt (u i)*Real.sqrt (v i)
def regMass (r:ι→ℝ) (ε:ℝ) (u v:ι→ℝ):ℝ:=geoMass r (fun i=>u i+ε) (fun i=>v i+ε)

lemma regMass_continuous (r:ι→ℝ) (ε:ℝ):Continuous (fun z:(ι→ℝ)×(ι→ℝ)=>regMass r ε z.1 z.2):=by
  unfold regMass geoMass
  apply continuous_finset_sum
  intro i _
  exact (continuous_const.mul (Real.continuous_sqrt.comp (((continuous_apply i).comp continuous_fst).add continuous_const))).mul
    (Real.continuous_sqrt.comp (((continuous_apply i).comp continuous_snd).add continuous_const))

def regWeight (r:ι→ℝ) (ε:ℝ) (u v:ι→ℝ) (i:ι):ℝ:=
  r i*Real.sqrt (v i+ε)/Real.sqrt (u i+ε)

/-- Directional first-order optimality on a genuine convex set, with the
regularization only used to avoid the zero-coordinate derivative issue. -/
theorem regMass_support {r:ι→ℝ} {ε:ℝ} (hε:0<ε) {U:Set (ι→ℝ)}
    (hU:Convex ℝ U) {u v:ι→ℝ} (hu:u∈U) (hu0:∀ i,0≤u i)
    (hv0:∀ i,0≤v i)
    (hMax:∀ u'∈U,regMass r ε u' v≤regMass r ε u v)
    {w:ι→ℝ} (hw:w∈U):
    ∑ i,regWeight r ε u v i*w i≤∑ i,regWeight r ε u v i*u i:=by
  let G:=fun t:ℝ=>∑ i,r i*Real.sqrt (u i+ε+t*(w i-u i))*Real.sqrt (v i+ε)
  have hG0:G 0=regMass r ε u v:=by simp [G,regMass,geoMass]
  have hGmax:IsMaxOn G (Icc (0:ℝ) 1) 0:=by
    intro t ht
    change G t≤G 0
    have hat:0≤1-t:=sub_nonneg.mpr ht.2
    have hSum:1-t+t=1:=by ring
    have hPt:(fun i=>u i+t*(w i-u i))∈U:=by
      have H:=hU hu hw hat ht.1 hSum
      convert H using 1;funext i;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [hG0,show G t=regMass r ε (fun i=>u i+t*(w i-u i)) v from by
      unfold G regMass geoMass
      apply sum_congr rfl;intro i _;congr 2;ring]
    exact hMax _ hPt
  have hDeriv (i:ι):
      HasDerivAt (fun t:ℝ=>r i*Real.sqrt (u i+ε+t*(w i-u i))*Real.sqrt (v i+ε))
        ((regWeight r ε u v i)*(w i-u i)/2) 0:=by
    have hAffine:HasDerivAt (fun t:ℝ=>u i+ε+t*(w i-u i)) (w i-u i) 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (w i-u i)).const_add (u i+ε)
    have H:=((hAffine.sqrt (by simp;linarith [hu0 i])).const_mul (r i)).mul_const (Real.sqrt (v i+ε))
    convert H using 1
    simp only [zero_mul,add_zero]
    unfold regWeight
    ring
  have hD:HasDerivAt G (∑ i,regWeight r ε u v i*(w i-u i)/2) 0:=
    HasDerivAt.sum (fun i _=>hDeriv i)
  have hT:(1:ℝ)∈posTangentConeAt (Icc (0:ℝ) 1) 0:=by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc (show (0:ℝ)≤1 by norm_num)]
  have hD0:=hGmax.localize.hasFDerivWithinAt_nonpos hD.hasFDerivAt.hasFDerivWithinAt hT
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul] at hD0
  have hE:(∑ i,regWeight r ε u v i*(w i-u i)/2)=
      ((∑ i,regWeight r ε u v i*w i)-(∑ i,regWeight r ε u v i*u i))/2:=by
    rw [←sum_sub_distrib,←sum_div]
    simp_rw [mul_sub]
  rw [hE] at hD0
  linarith

lemma regMass_symm (r:ι→ℝ) (ε:ℝ) (u v:ι→ℝ):
    regMass r ε u v=regMass r ε v u:=by
  unfold regMass geoMass
  apply sum_congr rfl;intro i _;ring

lemma regWeight_nonneg {r:ι→ℝ} (hr:∀ i,0≤r i) (ε:ℝ) (u v:ι→ℝ) (i:ι):
    0≤regWeight r ε u v i:=by unfold regWeight;exact div_nonneg (mul_nonneg (hr i) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
lemma regWeight_pos {r:ι→ℝ} {ε:ℝ} (hε:0<ε) {u v:ι→ℝ} (hu:∀ i,0≤u i) (hv:∀ i,0≤v i)
    (i:ι) (hr:0<r i):0<regWeight r ε u v i:=by
  unfold regWeight
  exact div_pos (mul_pos hr (Real.sqrt_pos.mpr (by linarith [hv i]))) (Real.sqrt_pos.mpr (by linarith [hu i]))

lemma regWeight_balance {r:ι→ℝ} {ε:ℝ} (hε:0<ε) {u v:ι→ℝ} (hu:∀ i,0≤u i) (hv:∀ i,0≤v i) (i:ι):
    regWeight r ε u v i*regWeight r ε v u i=(r i)^2:=by
  unfold regWeight
  field_simp [(Real.sqrt_pos.mpr (by linarith [hu i] :0<u i+ε)).ne',
    (Real.sqrt_pos.mpr (by linarith [hv i] :0<v i+ε)).ne']
  ring

lemma regWeight_mass {r:ι→ℝ} {ε:ℝ} (hε:0<ε) {u v:ι→ℝ} (hu:∀ i,0≤u i) (hv:∀ i,0≤v i):
    ∑ i,regWeight r ε u v i*(u i+ε)=regMass r ε u v:=by
  unfold regMass geoMass
  apply sum_congr rfl
  intro i _
  unfold regWeight
  have hU:0<u i+ε:=by linarith [hu i]
  field_simp [(Real.sqrt_pos.mpr hU).ne']
  calc
    _=r i*Real.sqrt (v i+ε)*(Real.sqrt (u i+ε))^2:=by rw [Real.sq_sqrt hU.le]
    _=_:=by ring

lemma regWeight_max_cost {r:ι→ℝ} (hr:∀ i,0≤r i) {ε:ℝ} (hε:0<ε) {U:Set (ι→ℝ)}
    (hU:Convex ℝ U) {u v:ι→ℝ} (hu:u∈U) (hu0:∀ i,0≤u i) (hv0:∀ i,0≤v i)
    (hMax:∀ u'∈U,regMass r ε u' v≤regMass r ε u v) {w:ι→ℝ} (hw:w∈U):
    ∑ i,regWeight r ε u v i*w i≤regMass r ε u v:=
  (regMass_support hε hU hu hu0 hv0 hMax hw).trans (calc
    _≤∑ i,regWeight r ε u v i*(u i+ε):=sum_le_sum (fun i _=>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (regWeight_nonneg hr _ _ _ _))
    _=_:=regWeight_mass hε hu0 hv0)

end
end R369.Actual
