import Directional.GaussianRandomizer
import R324.FiniteAverageMoment
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {I J:Type*}[Fintype I][Fintype J]

def gaussianMatrixPoint (a:J → I → ℝ)(z:I → ℝ):ℝ:=∑j,(realRandomSum (a j) z)^2
def gaussianMatrixVariance (a:J → I → ℝ):ℝ:=∑j,∑i,(a j i)^2
def gaussianMatrixMoment (a:J → I → ℝ)(p:ℝ):ℝ≥0∞:=
  ∫⁻z,ENNReal.ofReal ((gaussianMatrixPoint a z)^(p/2)) ∂realGaussianProduct I
lemma gaussianMatrixPoint_nonneg (a:J → I → ℝ)(z:I → ℝ):0 ≤ gaussianMatrixPoint a z:=
  Finset.sum_nonneg fun _ _=> sq_nonneg _
lemma gaussianMatrixVariance_nonneg (a:J → I → ℝ):0 ≤ gaussianMatrixVariance a:=
  Finset.sum_nonneg fun _ _=> Finset.sum_nonneg fun _ _=> sq_nonneg _
lemma gaussianMatrixPoint_measurable (a:J → I → ℝ):Measurable (gaussianMatrixPoint a):=
  Finset.univ.measurable_sum (fun j _=> (realRandomSum_measurable (a j)).pow_const 2)

lemma gaussian_row_sq_moment {p:ℝ}(hp:0 < p)(a:I → ℝ):
    (∫⁻z,ENNReal.ofReal (((realRandomSum a z)^2)^(p/2)) ∂realGaussianProduct I)=
      gaussianRealMoment p*ENNReal.ofReal ((∑i,(a i)^2)^(p/2)):=by
  have he:∀z:I → ℝ,((realRandomSum a z)^2)^(p/2)=|realRandomSum a z|^p:=by
    intro z
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  simp_rw [he]
  exact realRandomSum_moment hp a

lemma gaussianMatrix_second (a:J → I → ℝ):
    (∫⁻z,ENNReal.ofReal (gaussianMatrixPoint a z) ∂realGaussianProduct I)=
      gaussianRealMoment 2*ENNReal.ofReal (gaussianMatrixVariance a):=by
  unfold gaussianMatrixPoint gaussianMatrixVariance
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _=> sq_nonneg _)]
  rw [lintegral_finset_sum _ (fun j _=> ((realRandomSum_measurable (a j)).pow_const 2).ennreal_ofReal)]
  have he:∀j:J,(∫⁻z,ENNReal.ofReal ((realRandomSum (a j) z)^2) ∂realGaussianProduct I)=
      gaussianRealMoment 2*ENNReal.ofReal (∑i,(a j i)^2):=by
    intro j
    simpa using gaussian_row_sq_moment (p:=2) (by norm_num) (a j)
  simp_rw [he,←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=> Finset.sum_nonneg (fun i _=> sq_nonneg _))]
  
lemma gaussianMatrix_zero_row (a:I → ℝ)(ha:∑i,(a i)^2=0)(z:I → ℝ):realRandomSum a z=0:=by
  have h:∀i:I,a i=0:=by
    intro i
    have hi: (a i)^2 ≤ ∑i,(a i)^2:=Finset.single_le_sum (fun j _=> sq_nonneg (a j)) (Finset.mem_univ i)
    rw [ha] at hi
    nlinarith
  simp [realRandomSum,h]

/-- The true finite Gaussian Hilbert-vector moment. The estimates use
normalized row-variance Jensen and the probability second moment. -/
theorem gaussianMatrix_moment_bounds {p:ℝ}(hp:0 < p)(a:J → I → ℝ):
    min (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))*
      ENNReal.ofReal ((gaussianMatrixVariance a)^(p/2))
       ≤  gaussianMatrixMoment a p ∧
    gaussianMatrixMoment a p  ≤ 
      max (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))*
      ENNReal.ofReal ((gaussianMatrixVariance a)^(p/2)):=by
  let r:=p/2
  let S:=gaussianMatrixVariance a
  let B:J → ℝ:=fun j=> ∑i,(a j i)^2
  let Y:=fun j z=> (realRandomSum (a j) z)^2
  let ν:=realGaussianProduct I
  have hr:0 < r:=by unfold r;linarith
  have hB:∀j,0 ≤ B j:=fun j=> Finset.sum_nonneg (fun _ _=> sq_nonneg _)
  have hS:0 ≤ S:=gaussianMatrixVariance_nonneg a
  have hsum:∑j,B j=S:=rfl
  have hY:∀j z,0 ≤ Y j z:=fun _ _=> sq_nonneg _
  have hY0:∀j,B j=0 → ∀z,Y j z=0:=by
    intro j hj z
    unfold Y
    rw [gaussianMatrix_zero_row (a j) hj z,zero_pow (by norm_num:2≠0)]
  by_cases hS0:S=0
  · have hB0:∀j,B j=0:=by
      intro j
      have H:B j ≤ S:=hsum ▸ Finset.single_le_sum (fun j _=> hB j) (mem_univ j)
      exact le_antisymm (H.trans_eq hS0) (hB j)
    have hY0':∀z,gaussianMatrixPoint a z=0:=by intro z;unfold gaussianMatrixPoint;exact Finset.sum_eq_zero fun j _=> hY0 j (hB0 j) z
    unfold gaussianMatrixMoment
    simp only [hY0',show p/2=r from rfl,Real.zero_rpow hr.ne',ENNReal.ofReal_zero,lintegral_zero]
    change min _ _*ENNReal.ofReal (S^r)  ≤  0 ∧ 0 ≤ max _ _*ENNReal.ofReal (S^r)
    simp [hS0,Real.zero_rpow hr.ne']
  have hSp:0 < S:=lt_of_le_of_ne hS (Ne.symm hS0)
  let w:=fun j=> B j/S
  let q:=fun j z=> Y j z/B j
  have hw:∀j,0 ≤ w j:=fun j=> div_nonneg (hB j) hS
  have hq:∀j z,0 ≤ q j z:=fun j z=> div_nonneg (hY j z) (hB j)
  have hwSum:∑j,w j=1:=by
    unfold w
    rw [←Finset.sum_div,hsum,div_self hS0]
  have he:∀z,∑j,w j*q j z=gaussianMatrixPoint a z/S:=by
    intro z
    unfold w q gaussianMatrixPoint
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:B j=0
    · simp [h,hY0 j h z,Y]
    · change B j/S*(Y j z/B j)=Y j z/S
      field_simp [h,hS0] <;> ring
  let H:=fun z=> ENNReal.ofReal (S^r)*∑j,ENNReal.ofReal (w j)*ENNReal.ofReal ((q j z)^r)
  have hmQ:∀j,Measurable (q j):=fun j=> ((realRandomSum_measurable (a j)).pow_const 2).div_const (B j)
  have hmY:∀j,Measurable (Y j):=fun j=> (realRandomSum_measurable (a j)).pow_const 2
  have hmH:Measurable H:=measurable_const.mul (Finset.univ.measurable_sum
    (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal)))
  have hInt:∀j,(∫⁻z,ENNReal.ofReal (w j)*ENNReal.ofReal ((q j z)^r) ∂ν)=
      ENNReal.ofReal (w j)*gaussianRealMoment p:=by
    intro j
    by_cases h:B j=0
    · simp [w,h]
    have hpB:0 < B j:=lt_of_le_of_ne (hB j) (Ne.symm h)
    have hQ:∀z,ENNReal.ofReal ((q j z)^r)=
        ENNReal.ofReal ((Y j z)^r)*ENNReal.ofReal ((B j)^r)⁻¹:=by
      intro z
      unfold q
      rw [Real.div_rpow (hY j z) (hB j),div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (hY j z) _)]
    simp_rw [hQ]
    rw [lintegral_const_mul _ (((hmY j).pow_const r).ennreal_ofReal.mul_const _),lintegral_mul_const _ (((hmY j).pow_const r).ennreal_ofReal)]
    have hJ:=gaussian_row_sq_moment hp (a j)
    change (∫⁻z,ENNReal.ofReal ((Y j z)^r) ∂ν)=gaussianRealMoment p*ENNReal.ofReal ((B j)^r) at hJ
    rw [hJ]
    have hInv:ENNReal.ofReal ((B j)^r)*ENNReal.ofReal ((B j)^r)⁻¹=1:=by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hpB.le _),mul_inv_cancel₀ (Real.rpow_pos_of_pos hpB _).ne',ENNReal.ofReal_one]
    rw [mul_assoc (gaussianRealMoment p),hInv,mul_one]
  have hIntH:(∫⁻z,H z ∂ν)=ENNReal.ofReal (S^r)*gaussianRealMoment p:=by
    unfold H
    rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal))),
      lintegral_finset_sum _ (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal))]
    simp_rw [hInt]
    rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=> hw j),hwSum,ENNReal.ofReal_one,one_mul]
  have hLeft:∀z,ENNReal.ofReal (S^r)*ENNReal.ofReal ((∑j,w j*q j z)^r)=
      ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=by
    intro z
    rw [he,←ENNReal.ofReal_mul (Real.rpow_nonneg hS _),←Real.mul_rpow hS (div_nonneg (gaussianMatrixPoint_nonneg a z) hS)]
    congr 2
    field_simp [hS0]
  have hRight:∀z,ENNReal.ofReal (S^r)*ENNReal.ofReal (∑j,w j*(q j z)^r)=H z:=by
    intro z
    unfold H
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=> mul_nonneg (hw j) (Real.rpow_nonneg (hq j z) _))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [ENNReal.ofReal_mul (hw j)]
  let Z:=fun z:I → ℝ=> ENNReal.ofReal (gaussianMatrixPoint a z)
  have hmZ:Measurable Z:=(gaussianMatrixPoint_measurable a).ennreal_ofReal
  have hIntZ:(∫⁻z,Z z ∂ν)=gaussianRealMoment 2*ENNReal.ofReal S:=gaussianMatrix_second a
  have hPow:∀z,Z z^r=ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=
    fun z=> ENNReal.ofReal_rpow_of_nonneg (gaussianMatrixPoint_nonneg a z) hr.le
  have hPowInt:(∫⁻z,Z z^r ∂ν)=gaussianMatrixMoment a p:=by
    simp_rw [hPow];rfl
  have hSecondPow:(∫⁻z,Z z ∂ν)^r=(gaussianRealMoment 2)^r*ENNReal.ofReal (S^r):=by
    rw [hIntZ,ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.ofReal_rpow_of_nonneg hS hr.le]
  by_cases hR:1 ≤ r
  · have hJ:∀z,ENNReal.ofReal ((gaussianMatrixPoint a z)^r) ≤ H z:=by
      intro z
      have h:((∑j,w j*q j z)^r) ≤ ∑j,w j*(q j z)^r:=
        (convexOn_rpow hR).map_sum_le (fun j _=> hw j) hwSum (fun j _=> hq j z)
      have hpw:=mul_le_mul_left' (ENNReal.ofReal_le_ofReal h) (ENNReal.ofReal (S^r))
      rw [hLeft,hRight] at hpw
      exact hpw
    have hU:gaussianMatrixMoment a p ≤ gaussianRealMoment p*ENNReal.ofReal (S^r):=by
      unfold gaussianMatrixMoment
      exact (lintegral_mono hJ).trans_eq (hIntH.trans (mul_comm _ _))
    have hL:((gaussianRealMoment 2)^r)*ENNReal.ofReal (S^r) ≤ gaussianMatrixMoment a p:=by
      have h:=lintegral_prob_power_le ν Z hmZ hR
      rwa [hSecondPow,hPowInt] at h
    exact ⟨(mul_le_mul_right' (min_le_right _ _) _).trans hL,hU.trans (mul_le_mul_right' (le_max_left _ _) _)⟩
  · have hr1:r ≤ 1:=le_of_not_ge hR
    have hJ:∀z,H z ≤ ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=by
      intro z
      have h:(∑j,w j*(q j z)^r) ≤ ((∑j,w j*q j z)^r):=
        (Real.concaveOn_rpow hr.le hr1).le_map_sum (fun j _=> hw j) hwSum (fun j _=> hq j z)
      have hpw:=mul_le_mul_left' (ENNReal.ofReal_le_ofReal h) (ENNReal.ofReal (S^r))
      rwa [hRight,hLeft] at hpw
    have hL:gaussianRealMoment p*ENNReal.ofReal (S^r) ≤ gaussianMatrixMoment a p:=by
      unfold gaussianMatrixMoment
      exact ((mul_comm _ _).trans hIntH.symm).le.trans (lintegral_mono hJ)
    have hU:gaussianMatrixMoment a p ≤ (gaussianRealMoment 2)^r*ENNReal.ofReal (S^r):=by
      have h1:1 ≤ 1/r:=(le_div_iff₀ hr).2 (by simpa using hr1)
      have h:=lintegral_prob_power_le ν (fun z=> Z z^r) (hmZ.pow_const _) h1
      simp_rw [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp [hr.ne'],ENNReal.rpow_one] at h
      have h':=ENNReal.rpow_le_rpow h hr.le
      rw [←ENNReal.rpow_mul,show 1/r*r=1 by field_simp [hr.ne'],ENNReal.rpow_one,hSecondPow,hPowInt] at h'
      exact h'
    exact ⟨(mul_le_mul_right' (min_le_left _ _) _).trans hL,hU.trans (mul_le_mul_right' (le_max_right _ _) _)⟩

end
end Directional
