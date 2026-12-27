import Caloric.ActualStaticRowEnvelope
import Caloric.ActualSpatialGaussianLarge
import Caloric.ActualSpatialGaussianSmall

/-! Exact Gaussian convolution and counting for the source column
estimates. No sampling assumption: arbitrary centers in every actual
group are covered by a finite deterministic maximum argument. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset

lemma heatKernel_one_exp (z:Spatial 1) {t:ℝ} (ht:0<t) :
    exp (-‖z‖^2/(4*t))=√(4*π*t)*heatKernel z t := by
  unfold heatKernel
  rw [if_pos ht,Nat.cast_one,show (-(1:ℝ)/2)= -(1/2) by ring,Real.rpow_neg (by positivity),←sqrt_eq_rpow]
  field_simp [ne_of_gt (sqrt_pos.2 (show 0<4*π*t by positivity))] <;> ring

/-- Actual free Gaussian at the endpoint and the static local
comparison factor convolve exactly, with the true heat semigroup. -/
theorem actual_free_static_convolution (x c:Spatial 1){D r:ℝ}(hD:0<D)(hr:0<r):
    (∫⁻y:Spatial 1,heatWeight (y-x) D*ENNReal.ofReal (exp (-‖y-c‖^2/(16*r))))=
      ENNReal.ofReal (4*√(π*r)*heatKernel (c-x) (D+4*r)) := by
  have ht:0<4*r:=by positivity
  have hE (y:Spatial 1):exp (-‖y-c‖^2/(16*r))=4*√(π*r)*heatKernel (c-y) (4*r) := by
    rw [show 16*r=4*(4*r) by ring,norm_sub_rev,heatKernel_one_exp _ ht]
    have hs:√(4*π*(4*r))=4*√(π*r) := by
      rw [show 4*π*(4*r)=16*(π*r) by ring,sqrt_mul (by norm_num : (0:ℝ)≤16)]
      norm_num
    rw [hs]
  unfold heatWeight
  simp_rw [hE,ENNReal.ofReal_mul (by positivity :0≤4*√(π*r)),←mul_assoc]
  have hM:Measurable (fun y:Spatial 1=>ENNReal.ofReal (heatKernel (y-x) D)*ENNReal.ofReal (heatKernel (c-y) (4*r))) :=
    (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))).mul
      (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_const.sub measurable_id).prodMk measurable_const)))
  have hI:(fun y:Spatial 1=>ENNReal.ofReal (heatKernel (y-x) D)*ENNReal.ofReal (4*√(π*r))*ENNReal.ofReal (heatKernel (c-y) (4*r)))=
      (fun y=>ENNReal.ofReal (4*√(π*r))*(ENNReal.ofReal (heatKernel (y-x) D)*ENNReal.ofReal (heatKernel (c-y) (4*r)))) := by
    funext y;ac_rfl
  rw [hI,lintegral_const_mul _ hM,heatKernel_shifted_semigroup x c hD ht,←ENNReal.ofReal_mul (by positivity)]

/-- Completion of the square for the two actual long/short Gaussians.
The exact denominator 16D+32r is at most 48D, and the normalized
prefactor is at most 11√r, as required by the original column proof. -/
theorem actual_long_static_gaussian_product (x c:Spatial 1){D r:ℝ}(hD:1≤D)(hr:0<r)(hr1:r≤1):
    (∫⁻y:Spatial 1,ENNReal.ofReal (exp (-‖y-x‖^2/(16*D)))*ENNReal.ofReal (exp (-‖y-c‖^2/(32*r))))≤
      ENNReal.ofReal (11*√r*exp (-‖x-c‖^2/(48*D))) := by
  have hD0:0<D:=zero_lt_one.trans_le hD
  have h1:0<4*D:=by positivity
  have h2:0<8*r:=by positivity
  let A:=√(4*π*(4*D));let B:=√(4*π*(8*r));let C:=4*π*(4*D+8*r)
  have hA:0<A:=sqrt_pos.2 (by positivity)
  have hB:0<B:=sqrt_pos.2 (by positivity)
  have hC:0<C:=by unfold C;positivity
  have hEq(y:Spatial 1):ENNReal.ofReal (exp (-‖y-x‖^2/(16*D)))*ENNReal.ofReal (exp (-‖y-c‖^2/(32*r)))=
    ENNReal.ofReal (A*B)*(ENNReal.ofReal (heatKernel (y-x) (4*D))*ENNReal.ofReal (heatKernel (c-y) (8*r))) := by
    rw [show 16*D=4*(4*D) by ring,show 32*r=4*(8*r) by ring,heatKernel_one_exp _ h1,norm_sub_rev (y) c,heatKernel_one_exp _ h2]
    rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_mul hB.le,ENNReal.ofReal_mul hA.le]
    unfold A B
    simp only [mul_assoc,mul_left_comm,mul_comm]
  have hM:Measurable (fun y:Spatial 1=>ENNReal.ofReal (heatKernel (y-x) (4*D))*ENNReal.ofReal (heatKernel (c-y) (8*r))) :=
    (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))).mul
      (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_const.sub measurable_id).prodMk measurable_const)))
  simp_rw [hEq]
  rw [lintegral_const_mul _ hM,heatKernel_shifted_semigroup x c h1 h2,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold heatKernel
  have ht:0<4*D+8*r:=by positivity
  rw [if_pos ht,Nat.cast_one,show (-(1:ℝ)/2)= -(1/2) by ring,Real.rpow_neg hC.le,←sqrt_eq_rpow]
  change A*B*((√C)⁻¹*exp (-‖c-x‖^2/(4*(4*D+8*r))))≤_
  have hAC:A≤√C:=by unfold A C;apply sqrt_le_sqrt;nlinarith [pi_pos]
  have hAB : A*B/√C≤11*√r := by
    calc
      _≤√C*B/√C := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hB.le) (by positivity)
      _=B := by field_simp [ne_of_gt (sqrt_pos.2 hC)]
      _≤_ := by
        unfold B
        rw [show 4*π*(8*r)=32*π*r by ring,sqrt_mul (by positivity :0≤32*π)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (sqrt_le_sqrt (by nlinarith [pi_lt_d20] : 32*π≤(11:ℝ)^2)).trans_eq (sqrt_sq (by norm_num))
  have hExp:exp (-‖c-x‖^2/(4*(4*D+8*r)))≤exp (-‖x-c‖^2/(48*D)) := by
    apply exp_le_exp.mpr
    rw [norm_sub_rev]
    have hBound : ‖x-c‖^2/(48*D)≤‖x-c‖^2/(4*(4*D+8*r)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    simpa only [neg_div] using neg_le_neg hBound
  have he:A*B*((√C)⁻¹*exp (-‖c-x‖^2/(4*(4*D+8*r))))=(A*B/√C)*exp (-‖c-x‖^2/(4*(4*D+8*r))) := by ring
  rw [he]
  exact mul_le_mul hAB hExp (exp_nonneg _) (by positivity)

/-- A finite cover of each group may contain fewer than M centers.
Choose its true maximum; the Gaussian counting theorem for a single
point per group then controls the total without artificial padding. -/
lemma actual_finite_group_sum_from_choice_bound {E:Type*}[Fintype E] {X:Type*}
    (S:E→ Finset X)(hS:∀e,(S e).Nonempty)(M B:ℝ)(hM:0≤M)
    (hCard:∀e,((S e).card:ℝ)≤M)(F:X→ℝ)(hF:∀x,0≤F x)
    (hBound:∀x:E→ X,(∀e,x e∈S e)→ (∑e,F (x e))≤B):
    (∑e,∑x∈S e,F x)≤M*B := by
  classical
  have hMax(e:E):∃x∈S e,∀y∈S e,F y≤F x:=by
    obtain ⟨x,hx,hmax⟩:=(S e).exists_max_image F (hS e)
    exact ⟨x,hx,hmax⟩
  choose x hx hMax using hMax
  calc
    _≤∑e,((S e).card:ℝ)*F (x e) := by
      apply sum_le_sum
      intro e he
      exact (sum_le_sum (fun y hy=>hMax e y hy)).trans_eq (by rw [sum_const,nsmul_eq_mul])
    _≤∑e,M*F (x e) := sum_le_sum (fun e _=>mul_le_mul_of_nonneg_right (hCard e) (hF _))
    _≤_ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (hBound x hx) hM

end Caloric.Actual
