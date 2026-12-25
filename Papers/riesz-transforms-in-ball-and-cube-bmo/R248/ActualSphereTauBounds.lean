import R248.ActualSphereBetaProbability
import R248.ActualSphereScalarBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

lemma sphereBetaWeight_pos {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    0<sphereBetaWeight ρ v:=by
  unfold sphereBetaWeight
  apply Real.rpow_pos_of_pos
  have hρsq:ρ^2<1:=by nlinarith
  have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
  linarith
lemma sphereBetaWeight_contOn {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    ContinuousOn (sphereBetaWeight ρ) (Icc 0 1) :=by
  unfold sphereBetaWeight
  have hf:Continuous (fun v:ℝ=>1-ρ^2*v):=by fun_prop
  exact hf.continuousOn.rpow_const (fun v hv=>Or.inl (by
    have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    have hρsq:ρ^2<1:=by nlinarith
    linarith))
lemma sphereBetaWeight_measurable (ρ:ℝ):Measurable (sphereBetaWeight ρ):=by unfold sphereBetaWeight;fun_prop
lemma sphereBetaWeight_le {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    sphereBetaWeight ρ v≤(1-ρ)^(-(1/2:ℝ)) :=by
  unfold sphereBetaWeight
  apply Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ1)
  · have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    nlinarith [sq_nonneg ρ]
  · norm_num
lemma sphereBetaWeight_ge_one {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    1≤sphereBetaWeight ρ v:=by
  unfold sphereBetaWeight
  calc
    1 = (1:ℝ)^(-(1/2:ℝ)) := (Real.one_rpow _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_nonpos
      · have h:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
        have hρsq:ρ^2<1:=by nlinarith
        linarith
      · nlinarith [mul_nonneg (sq_nonneg ρ) hv.1]
      · norm_num

def sphereBetaWeightDr (ρ v:ℝ):ℝ :=ρ*v*(1-ρ^2*v)^(-(3/2:ℝ))
def sphereTauDr (d l:ℕ) (ρ:ℝ):ℝ :=
  ∫ v, ((l:ℝ)*(ρ*v)^(l-1)*v*sphereBetaWeight ρ v+
      (ρ*v)^l*sphereBetaWeightDr ρ v) ∂sphereBetaProb d

lemma sphereBetaWeight_hasDeriv {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    HasDerivAt (fun r=>sphereBetaWeight r v) (sphereBetaWeightDr ρ v) ρ := by
  unfold sphereBetaWeight sphereBetaWeightDr
  have hD:0<1-ρ^2*v:=by
    have hh:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)
    have hρsq:ρ^2<1:=by nlinarith
    linarith
  have h:=((hasDerivAt_const ρ (1:ℝ)).sub ((hasDerivAt_pow 2 ρ).mul_const v)).rpow_const
    (p:=-(1/2:ℝ)) (Or.inl hD.ne')
  norm_num at h
  convert h using 1 <;> ring

lemma sphereTau_integrand_hasDeriv (l:ℕ) {ρ v:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (hv:v∈Icc 0 1):
    HasDerivAt (fun r=>sphereBetaWeight r v*(r*v)^l)
      ((l:ℝ)*(ρ*v)^(l-1)*v*sphereBetaWeight ρ v+(ρ*v)^l*sphereBetaWeightDr ρ v) ρ :=by
  have h:= (sphereBetaWeight_hasDeriv hρ hρ1 hv).mul (HasDerivAt.pow l ((hasDerivAt_id ρ).mul_const v))
  convert h using 1 <;> simp <;> ring

lemma sphereTau_integrand_contOn (l:ℕ) {a b:ℝ} (ha:0≤a) (hb:b<1):
    ContinuousOn (fun p:ℝ×ℝ=>sphereBetaWeight p.1 p.2*(p.1*p.2)^l) (Icc a b ×ˢ Icc 0 1) := by
  unfold sphereBetaWeight
  have hD:Continuous (fun p:ℝ×ℝ=>1-p.1^2*p.2):=by fun_prop
  have hpos:∀ p∈Icc a b ×ˢ Icc (0:ℝ) 1,0<1-p.1^2*p.2:=by
    intro p hp
    have hp0:=ha.trans hp.1.1
    have hp1:=hp.1.2.trans_lt hb
    have h:=mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg p.1)
    have hsq:p.1^2<1:=by nlinarith
    linarith
  exact (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne')).mul
    (((continuous_fst.mul continuous_snd).pow l).continuousOn)
lemma sphereTau_integrandDr_contOn (l:ℕ) {a b:ℝ} (ha:0≤a) (hb:b<1):
    ContinuousOn (fun p:ℝ×ℝ=>(l:ℝ)*(p.1*p.2)^(l-1)*p.2*sphereBetaWeight p.1 p.2+
      (p.1*p.2)^l*sphereBetaWeightDr p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
  unfold sphereBetaWeight sphereBetaWeightDr
  have hD:Continuous (fun p:ℝ×ℝ=>1-p.1^2*p.2):=by fun_prop
  have hpos:∀ p∈Icc a b ×ˢ Icc (0:ℝ) 1,0<1-p.1^2*p.2:=by
    intro p hp
    have hp0:=ha.trans hp.1.1
    have hp1:=hp.1.2.trans_lt hb
    have h:=mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg p.1)
    have hsq:p.1^2<1:=by nlinarith
    linarith
  have hP:Continuous (fun p:ℝ×ℝ=>(l:ℝ)*(p.1*p.2)^(l-1)*p.2):=by fun_prop
  have hQ:Continuous (fun p:ℝ×ℝ=>(p.1*p.2)^l):=by fun_prop
  exact (hP.continuousOn.mul (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne'))).add
    (hQ.continuousOn.mul ((continuous_fst.mul continuous_snd).continuousOn.mul
      (hD.continuousOn.rpow_const (fun p hp=>Or.inl (hpos p hp).ne'))))

lemma sphereTau_nonneg_le {d:ℕ} (hd:2≤d) (l:ℕ) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    0≤sphereTau d l ρ ∧ sphereTau d l ρ≤(1-ρ)^(-(1/2:ℝ))*ρ^l := by
  letI:=sphereBetaProb_probability hd
  rw [sphereTau_beta_prob hd]
  have hi:Integrable (fun v=>sphereBetaWeight ρ v*(ρ*v)^l) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd
    ((sphereBetaWeight_contOn hρ hρ1).mul ((continuous_const.mul continuous_id).pow l).continuousOn)
    ((sphereBetaWeight_measurable ρ).mul ((measurable_const.mul measurable_id).pow_const l))
  have hnon:0≤ᵐ[sphereBetaProb d] (fun v=>sphereBetaWeight ρ v*(ρ*v)^l):=
    (sphereBetaProb_ae_mem d).mono (fun v hv=>mul_nonneg (sphereBetaWeight_pos hρ hρ1 ⟨hv.1.le,hv.2.le⟩).le
      (pow_nonneg (mul_nonneg hρ hv.1.le) _))
  refine ⟨integral_nonneg_of_ae hnon,?_⟩
  calc
    _≤∫ v:ℝ,(1-ρ)^(-(1/2:ℝ))*ρ^l ∂sphereBetaProb d :=by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [sphereBetaProb_ae_mem d] with v hv
      exact mul_le_mul (sphereBetaWeight_le hρ hρ1 ⟨hv.1.le,hv.2.le⟩)
        (pow_le_pow_left₀ (mul_nonneg hρ hv.1.le) (by nlinarith [mul_le_mul_of_nonneg_left hv.2.le hρ]) _)
        (pow_nonneg (mul_nonneg hρ hv.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr hρ1.le) _)
    _=_:=by simp [integral_const]

#print axioms sphereTau_nonneg_le
end
end R248.Actual
