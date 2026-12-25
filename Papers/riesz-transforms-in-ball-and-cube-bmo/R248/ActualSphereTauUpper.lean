import R248.ActualSphereTauDifferential
import R248.ActualSphereScalarBounds
namespace R248.Actual
open Set Filter MeasureTheory
open R248.ActualSphereScalar
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereGeom_degree {r:ℝ} (hr:0<r) (hr1:r<1) (l:ℕ):
    (l:ℝ)*r^(l-1)≤(1-r)⁻¹:=by
  induction l with
  | zero=>simp;exact hr1.le
  | succ k ih=>
    by_cases hk:k=0
    · simp [hk];exact (le_inv_comm₀ (by norm_num) (sub_pos.mpr hr1)).mpr (by norm_num;linarith)
    have hpow:r^k=r^(k-1)*r:=by rw [←pow_succ,show k-1+1=k by omega]
    have h1:r^k≤1:=pow_le_one₀ hr.le hr1.le
    rw [Nat.succ_sub_one,Nat.cast_succ]
    calc
      _= (k:ℝ)*r^(k-1)*r+r^k:=by rw [hpow];ring
      _≤(1-r)⁻¹*r+1:=add_le_add (mul_le_mul_of_nonneg_right ih hr.le) h1
      _=(1-r)⁻¹:=by field_simp [ne_of_gt (sub_pos.mpr hr1)] <;> ring

lemma sphereGeom_degree_small {r:ℝ} (hr:0<r) (hr1:r≤1/2) {l:ℕ} (hl:2≤l):
    (l:ℝ)*r^(l-1)≤4*r:=by
  have H:∀ k:ℕ,((k:ℝ)+2)*r^k≤4:=by
    intro k
    induction k with
    | zero=>norm_num
    | succ k ih=>
      rw [Nat.cast_succ,pow_succ]
      have h:(k:ℝ)+1+2≤2*((k:ℝ)+2):=by linarith
      calc
        _≤(2*((k:ℝ)+2))*(r^k*r):=mul_le_mul_of_nonneg_right h (by positivity)
        _=(((k:ℝ)+2)*r^k)*(2*r):=by ring
        _≤4*1:=mul_le_mul ih (by linarith) (by positivity) (by norm_num)
        _=4:=by ring
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hl
  subst l
  rw [show 2+k-1=k+1 by omega,Nat.cast_add,pow_succ]
  have h:=mul_le_mul_of_nonneg_right (H k) hr.le
  push_cast
  convert h using 1 <;> ring

lemma sphereBetaDr_bound {r v:ℝ} (hr:0≤r) (hr1:r<1) (hv:v∈Icc 0 1):
    0≤sphereBetaWeightDr r v ∧ sphereBetaWeightDr r v≤(1-r)^(-(3/2:ℝ)):=by
  have hp:0<1-r:=sub_pos.mpr hr1
  have hh:1-r≤1-r^2*v:=by
    have H:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg r)
    nlinarith
  have hP:0<1-r^2*v:=hp.trans_le hh
  unfold sphereBetaWeightDr
  refine ⟨mul_nonneg (mul_nonneg hr hv.1) (Real.rpow_nonneg hP.le _),?_⟩
  have h:=Real.rpow_le_rpow_of_nonpos hp hh (by norm_num:-(3/2:ℝ)≤0)
  have hrv:r*v≤1:=(mul_le_mul_of_nonneg_left hv.2 hr).trans (by simpa using hr1.le)
  exact (mul_le_mul_of_nonneg_right hrv (Real.rpow_nonneg hP.le _) |>.trans_eq (one_mul _)).trans h

lemma sphereTauDr_integrable {d:ℕ} (hd:2≤d) (l:ℕ) {r:ℝ} (hr:0≤r) (hr1:r<1):
    Integrable (fun v=>((l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+
      (r*v)^l*sphereBetaWeightDr r v)) (sphereBetaProb d):=by
  apply sphereBetaProb_integrable_contOn hd
  · exact (sphereTau_integrandDr_contOn l hr hr1).comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨⟨le_rfl,le_rfl⟩,hv⟩)
  · unfold sphereBetaWeight sphereBetaWeightDr
    fun_prop
lemma sphereTauIntegrand_integrable {d:ℕ} (hd:2≤d) (l:ℕ) {r:ℝ} (hr:0≤r) (hr1:r<1):
    Integrable (fun v=>sphereBetaWeight r v*(r*v)^l) (sphereBetaProb d):=
  sphereBetaProb_integrable_contOn hd ((sphereBetaWeight_contOn hr hr1).mul ((continuous_const.mul continuous_id).pow l).continuousOn)
    ((sphereBetaWeight_measurable r).mul ((measurable_const.mul measurable_id).pow_const l))

lemma sphereTauDr_large {d:ℕ} (hd:2≤d) (l:ℕ) {r:ℝ} (hr:0<r) (hr1:r<1):
    0≤sphereTauDr d l r ∧ sphereTauDr d l r≤2*(1-r)^(-(3/2:ℝ)):=by
  letI:=sphereBetaProb_probability hd
  have hi:=sphereTauDr_integrable hd l hr.le hr1
  unfold sphereTauDr
  have hnon:∀ v∈Icc (0:ℝ) 1,0≤(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v:=by
    intro v hv
    have hW:=sphereBetaWeight_pos hr.le hr1 hv
    have hD:=(sphereBetaDr_bound hr.le hr1 hv).1
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hr.le hv.1) _)) hv.1) hW.le)
      (mul_nonneg (pow_nonneg (mul_nonneg hr.le hv.1) _) hD)
  refine ⟨integral_nonneg_of_ae ((sphereBetaProb_ae_mem d).mono (fun v hv=>hnon v ⟨hv.1.le,hv.2.le⟩)),?_⟩
  calc
    _≤∫ v:ℝ,2*(1-r)^(-(3/2:ℝ)) ∂sphereBetaProb d:=by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [sphereBetaProb_ae_mem d] with v hv
      have hv':v∈Icc (0:ℝ) 1:=⟨hv.1.le,hv.2.le⟩
      have hrv:r*v≤r:=mul_le_of_le_one_right hr.le hv.2.le
      have hrv0:0≤r*v:=mul_nonneg hr.le hv.1.le
      have hW:=sphereBetaWeight_le hr.le hr1 hv'
      have hW0:0≤sphereBetaWeight r v:=(sphereBetaWeight_pos hr.le hr1 hv').le
      have hD:=sphereBetaDr_bound hr.le hr1 hv'
      have hG:=sphereGeom_degree hr hr1 l
      have hFirst:(l:ℝ)*(r*v)^(l-1)*v≤(1-r)⁻¹:=by
        calc
          _≤((l:ℝ)*r^(l-1))*1:=mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrv0 hrv _) (Nat.cast_nonneg _))
            hv.2.le hv.1.le (by positivity)
          _≤_:=by simpa using hG
      have hF:=mul_le_mul hFirst hW hW0 (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
      have hS:=mul_le_mul (pow_le_one₀ (n:=l) hrv0 (hrv.trans hr1.le)) hD.2 hD.1 (by norm_num: (0:ℝ)≤1)
      have hE:(1-r)⁻¹*(1-r)^(-(1/2:ℝ))=(1-r)^(-(3/2:ℝ)):=by
        rw [←Real.rpow_neg_one,←Real.rpow_add (sub_pos.mpr hr1)];norm_num
      rw [hE] at hF
      linarith
    _=_:=by simp

lemma sphereBetaWeight_small {r v:ℝ} (hr:0≤r) (hr1:r≤1/2) (hv:v∈Icc 0 1):
    1≤sphereBetaWeight r v ∧ sphereBetaWeight r v≤2 ∧
      |sphereBetaWeight r v-1|≤2*r^2 ∧ 0≤sphereBetaWeightDr r v ∧ sphereBetaWeightDr r v≤8*r :=by
  have hrv:r^2*v≤r^2:=mul_le_of_le_one_right (sq_nonneg _) hv.2
  have hX:3/4≤1-r^2*v:=by nlinarith
  have hX0:0<1-r^2*v:=by linarith
  let x:=Real.sqrt (1-r^2*v)
  have hx:0<x:=Real.sqrt_pos.mpr hX0
  have hx2:x^2=1-r^2*v:=Real.sq_sqrt hX0.le
  have hx1:1/2≤x:=by nlinarith
  have hxU:x≤1:=by nlinarith [mul_nonneg (sq_nonneg r) hv.1]
  have hW:sphereBetaWeight r v=x⁻¹:=by
    unfold sphereBetaWeight x
    rw [Real.rpow_neg hX0.le,Real.sqrt_eq_rpow]
  have hDr:sphereBetaWeightDr r v=r*v*x⁻¹^3:=by
    unfold sphereBetaWeightDr x
    rw [Real.rpow_neg hX0.le,inv_pow,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hX0.le]
    norm_num
  rw [hW,hDr]
  have hi0:0≤x⁻¹:=by positivity
  have hi: x⁻¹≤2:=(inv_le_comm₀ hx (by norm_num)).mpr (by norm_num;exact hx1)
  have hi1:1≤x⁻¹:=(le_inv_comm₀ (by norm_num) hx).mpr (by simpa using hxU)
  have hdiff:0≤x⁻¹-1:=by linarith
  have he:x⁻¹-1=r^2*v/(x*(1+x)):=by
    field_simp [hx.ne',show 1+x≠0 by positivity]
    nlinarith [hx2]
  refine ⟨hi1,hi,?_,mul_nonneg (mul_nonneg hr hv.1) (pow_nonneg hi0 3),?_⟩
  · rw [abs_of_nonneg hdiff,he]
    apply (div_le_iff₀ (mul_pos hx (by positivity))).mpr
    have hh:1/2≤x*(1+x):=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg r)]
  · have hvp:r*v≤r:=mul_le_of_le_one_right hr hv.2
    have H:=pow_le_pow_left₀ hi0 hi 3
    nlinarith [mul_le_mul hvp H (pow_nonneg hi0 3) hr]

lemma sphereTau_linear_moment_integrable {d:ℕ} (hd:2≤d):
    Integrable (fun v:ℝ=>v) (sphereBetaProb d):=
  sphereBetaProb_integrable_contOn hd continuous_id.continuousOn measurable_id

lemma sphereTauDr_small {d:ℕ} (hd:2≤d) (l:ℕ) {r:ℝ} (hr:0<r) (hr1:r≤1/2):
    |sphereTauDr d l r-(if l=1 then 1-1/(d:ℝ) else 0)|≤16*r:=by
  letI:=sphereBetaProb_probability hd
  have hlt:r<1:=by linarith
  have hi:=sphereTauDr_integrable hd l hr.le hlt
  let G:=fun v=>((l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v)
  let M:=fun v:ℝ=>if l=1 then v else 0
  have hMi:Integrable M (sphereBetaProb d):=by unfold M;split_ifs;exact sphereTau_linear_moment_integrable hd;exact integrable_zero _ _ _
  have hM:(∫ v,M v ∂sphereBetaProb d)=(if l=1 then 1-1/(d:ℝ) else 0):=by
    unfold M;split_ifs;exact sphereBetaProb_first_moment hd;simp
  rw [sphereTauDr,←hM,←integral_sub hi hMi]
  have hBound:∀ v∈Icc (0:ℝ) 1,|G v-M v|≤16*r:=by
    intro v hv
    obtain ⟨hw1,hw2,hw3,hD0,hD⟩:=sphereBetaWeight_small hr.le hr1 hv
    have hrv0:0≤r*v:=mul_nonneg hr.le hv.1
    have hrv:r*v≤r:=mul_le_of_le_one_right hr.le hv.2
    have hrv1:r*v≤1:=hrv.trans (by linarith)
    by_cases hl:l=1
    · subst l
      unfold G M
      simp only [Nat.cast_one,Nat.sub_self,pow_zero,mul_one,one_mul,pow_one,if_true]
      have he:v*sphereBetaWeight r v+r*v*sphereBetaWeightDr r v-v=
          v*(sphereBetaWeight r v-1)+(r*v)*sphereBetaWeightDr r v:=by ring
      rw [he,abs_of_nonneg (add_nonneg (mul_nonneg hv.1 (by linarith)) (mul_nonneg hrv0 hD0))]
      have hw:sphereBetaWeight r v-1≤2*r^2:=le_trans (le_abs_self _) hw3
      have hFirst:=mul_le_mul hv.2 hw (by linarith : 0≤sphereBetaWeight r v-1) (by norm_num: (0:ℝ)≤1)
      have hSecond:=mul_le_mul hrv hD hD0 hr.le
      nlinarith
    · have hnon:0≤G v:=by
        unfold G
        exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrv0 _)) hv.1) (by linarith)) (mul_nonneg (pow_nonneg hrv0 _) hD0)
      have hG':G v≤16*r:=by
        by_cases hz:l=0
        · simp [G,hz];linarith
        · have h2:2≤l:=by omega
          have H:=sphereGeom_degree_small hr hr1 h2
          have hFirst:(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v≤(4*r)*2:=by
            apply mul_le_mul _ hw2 (by linarith) (by positivity)
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrv0 hrv _) (Nat.cast_nonneg _)) hv.2 hv.1 (by positivity)).trans (by simpa using H)
          have hSecond:=mul_le_mul (pow_le_one₀ (n:=l) hrv0 hrv1) hD hD0 (by norm_num:(0:ℝ)≤1)
          unfold G
          linarith
      simpa [M,hl,abs_of_nonneg hnon] using hG'
  have H:=norm_integral_le_of_norm_le (μ:=sphereBetaProb d) (integrable_const (16*r)) (f:=fun v=>G v-M v)
    ((sphereBetaProb_ae_mem d).mono (fun v hv=>by rw [Real.norm_eq_abs];exact hBound v ⟨hv.1.le,hv.2.le⟩))
  simpa [Real.norm_eq_abs] using H

lemma sphereTau_div_small {d:ℕ} (hd:2≤d) (l:ℕ) {r:ℝ} (hr:0<r) (hr1:r≤1/2) (hl:1≤l):
    Real.sqrt (tangentialLambda d l)*|sphereTau d l r/r-(if l=1 then 1-1/(d:ℝ) else 0)|≤
      8*Real.sqrt (d:ℝ)*r:=by
  letI:=sphereBetaProb_probability hd
  have hlt:r<1:=by linarith
  have hS:Real.sqrt (tangentialLambda d l)≤Real.sqrt (d:ℝ)*(l:ℝ):=by
    have hdR:2≤(d:ℝ):=by exact_mod_cast hd
    have hlR:1≤(l:ℝ):=by exact_mod_cast hl
    unfold tangentialLambda
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hm:0≤(l:ℝ)*(((d:ℝ)-1)*((l:ℝ)-1)+1):=mul_nonneg (by positivity) (by nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (sub_nonneg.mpr hlR)])
    nlinarith
  by_cases h1:l=1
  · subst l
    rw [if_pos rfl,sphereTau_beta_prob hd]
    have hV:=sphereTauIntegrand_integrable hd 1 hr.le hlt
    let F:=fun v=>sphereBetaWeight r v*v
    have hF:Integrable F (sphereBetaProb d):=by
      apply (hV.div_const r).congr
      exact Eventually.of_forall (fun v=>by unfold F;simp;field_simp [hr.ne'] <;> ring)
    have he:(∫ v,sphereBetaWeight r v*(r*v)^1 ∂sphereBetaProb d)/r=(∫ v,F v ∂sphereBetaProb d):=by
      rw [←integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall (fun v=>by unfold F;simp;field_simp [hr.ne'] <;> ring)
    rw [he,←sphereBetaProb_first_moment hd,←integral_sub hF (sphereTau_linear_moment_integrable hd)]
    have H:=norm_integral_le_of_norm_le (μ:=sphereBetaProb d) (integrable_const (2*r^2)) (f:=fun v=>F v-v)
      ((sphereBetaProb_ae_mem d).mono (fun v hv=>by
        obtain ⟨hw1,hw2,hw3,_,_⟩:=sphereBetaWeight_small hr.le hr1 ⟨hv.1.le,hv.2.le⟩
        change |F v-v|≤2*r^2
        unfold F
        rw [show sphereBetaWeight r v*v-v=(sphereBetaWeight r v-1)*v by ring,abs_mul,abs_of_nonneg hv.1.le]
        exact (mul_le_mul hw3 hv.2.le hv.1.le (by positivity)).trans_eq (by ring)))
    simp [Real.norm_eq_abs] at H
    have hin:=mul_le_mul hS H (abs_nonneg _) (by positivity:0≤Real.sqrt (d:ℝ)*(1:ℕ))
    push_cast at hin
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (show 0≤r-r^2 by nlinarith)]
  · rw [if_neg h1,sub_zero,abs_of_nonneg (div_nonneg (sphereTau_nonneg_le hd l hr.le hlt).1 hr.le)]
    have ht:(sphereTau d l r/r)≤2*r^(l-1):=by
      have hi:=sphereTauIntegrand_integrable hd l hr.le hlt
      rw [sphereTau_beta_prob hd]
      apply (div_le_iff₀ hr).mpr
      rw [mul_assoc,←pow_succ,show l-1+1=l by omega]
      calc
        _≤∫ v:ℝ,2*r^l ∂sphereBetaProb d:=by
          apply integral_mono_ae hi (integrable_const _)
          filter_upwards [sphereBetaProb_ae_mem d] with v hv
          have H:=sphereBetaWeight_small hr.le hr1 ⟨hv.1.le,hv.2.le⟩
          have hrv: r*v≤r:=mul_le_of_le_one_right hr.le hv.2.le
          exact mul_le_mul H.2.1 (pow_le_pow_left₀ (mul_nonneg hr.le hv.1.le) hrv _) (pow_nonneg (mul_nonneg hr.le hv.1.le) _) (by norm_num)
        _=_:=by simp
    have H:=sphereGeom_degree_small hr hr1 (l:=l) (by omega)
    calc
      _≤(Real.sqrt (d:ℝ)*(l:ℝ))*(2*r^(l-1)):=mul_le_mul hS ht
        (div_nonneg (sphereTau_nonneg_le hd l hr.le hlt).1 hr.le) (by positivity)
      _=2*Real.sqrt (d:ℝ)*((l:ℝ)*r^(l-1)):=by ring
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg (d:ℝ))]

#print axioms sphereTauDr_large
#print axioms sphereTauDr_small
#print axioms sphereTau_div_small
end
end R248.Actual
