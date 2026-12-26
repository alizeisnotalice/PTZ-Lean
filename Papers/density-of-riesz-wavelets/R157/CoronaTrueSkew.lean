import R157.CoronaPhiCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
namespace R157
open Set Filter Finset Function Complex
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {ι:Type*}[Fintype ι]

def coronaSkew (f:ι→ℂ→ℂ)(h:ℂ→ℂ)(i j:ι)(z:ℂ):ℂ:=
  (coronaPhi f i z*wirtingerBar (coronaPhi f j) z-
   coronaPhi f j z*wirtingerBar (coronaPhi f i) z)*h z
lemma coronaSkew_antisymm (f:ι→ℂ→ℂ)(h:ℂ→ℂ)(i j:ι)(z:ℂ):
    coronaSkew f h j i z= -coronaSkew f h i j z:=by
  unfold coronaSkew;ring

lemma coronaBar_partition_zero (f:ι→ℂ→ℂ){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z≠0)
    {z:ℂ}(hz:z∈U):∑i,f i z*wirtingerBar (coronaPhi f i) z=0:=by
  have hEq:(fun w=>∑i,f i w*coronaPhi f i w)=ᶠ[𝓝 z] (fun _=>1):=by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact coronaPhi_partition f (hD w hw)
  have H:=wirtingerBar_eventuallyEq hEq
  have hdiff:∀i,DifferentiableAt ℂ (f i) z:=fun i=>(hf i z hz).differentiableAt
  rw [wirtingerBar_sum Finset.univ (fun i w=>f i w*coronaPhi f i w) (fun i _=>((hdiff i).restrictScalars ℝ).mul
    (coronaPhi_diff f i hdiff (hD z hz)))] at H
  have hC:wirtingerBar (fun _ :ℂ=>(1:ℂ)) z=0:=by simp [wirtingerBar,fderiv_const]
  have hS:∀i,wirtingerBar (fun w=>f i w*coronaPhi f i w) z=
      f i z*wirtingerBar (coronaPhi f i) z:=by
    intro i
    rw [wirtingerBar_mul ((hdiff i).restrictScalars ℝ) (coronaPhi_diff f i hdiff (hD z hz)),
      holomorphic_wirtingerBar (hdiff i),zero_mul,zero_add]
  simp_rw [hS,hC] at H
  exact H

lemma coronaSkew_koszul (f:ι→ℂ→ℂ)(h:ℂ→ℂ){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z≠0)
    (i:ι){z:ℂ}(hz:z∈U):
    h z*wirtingerBar (coronaPhi f i) z+∑j,f j z*coronaSkew f h i j z=0:=by
  unfold coronaSkew
  have H:∑j,f j z*((coronaPhi f i z*wirtingerBar (coronaPhi f j) z-
       coronaPhi f j z*wirtingerBar (coronaPhi f i) z)*h z)=
       (coronaPhi f i z*(∑j,f j z*wirtingerBar (coronaPhi f j) z)-
        (∑j,f j z*coronaPhi f j z)*wirtingerBar (coronaPhi f i) z)*h z:=by
    rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [H,coronaBar_partition_zero f hU hf hD hz,coronaPhi_partition f (hD z hz)]
  ring

lemma coronaSkew_Z (f:ι→ℂ→ℂ)(h:ℂ→ℂ){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z≠0)
    (i j:ι){z:ℂ}(hz:z∈U)(hh:AnalyticAt ℂ h z):
    wirtingerZ (coronaSkew f h i j) z=
      (wirtingerZ (coronaPhi f i) z*wirtingerBar (coronaPhi f j) z+
       coronaPhi f i z*wirtingerZ (fun w=>wirtingerBar (coronaPhi f j) w) z-
       wirtingerZ (coronaPhi f j) z*wirtingerBar (coronaPhi f i) z-
       coronaPhi f j z*wirtingerZ (fun w=>wirtingerBar (coronaPhi f i) w) z)*h z+
      (coronaPhi f i z*wirtingerBar (coronaPhi f j) z-
       coronaPhi f j z*wirtingerBar (coronaPhi f i) z)*deriv h z:=by
  have hd:∀i,DifferentiableAt ℝ (coronaPhi f i) z:=fun i=>
    coronaPhi_diff f i (fun j=>(hf j z hz).differentiableAt) (hD z hz)
  have hb:∀i,DifferentiableAt ℝ (fun w=>wirtingerBar (coronaPhi f i) w) z:=fun i=>
    coronaPhi_Bar_diff f i hU hf hD hz
  unfold coronaSkew
  rw [wirtingerZ_mul (F:=fun w=>coronaPhi f i w*wirtingerBar (coronaPhi f j) w-coronaPhi f j w*wirtingerBar (coronaPhi f i) w) (((hd i).mul (hb j)).sub ((hd j).mul (hb i)))
    (hh.differentiableAt.restrictScalars ℝ),
    wirtingerZ_sub (F:=fun w=>coronaPhi f i w*wirtingerBar (coronaPhi f j) w)
      (G:=fun w=>coronaPhi f j w*wirtingerBar (coronaPhi f i) w) ((hd i).mul (hb j)) ((hd j).mul (hb i)),
    wirtingerZ_mul (hd i) (hb j),wirtingerZ_mul (hd j) (hb i),
    holomorphic_wirtingerZ hh.differentiableAt]
  ring

lemma coronaPhiBound0_nonneg {M K:ℝ}(hM:0≤M)(hK:0≤K):0≤coronaPhiBound0 M K:=by
  unfold coronaPhiBound0;positivity
lemma coronaPhiBound1_nonneg {M K:ℝ}(hM:0≤M)(hK:0≤K):0≤coronaPhiBound1 M K:=by
  unfold coronaPhiBound1;positivity
lemma coronaPhiBound2_nonneg {M K:ℝ}(hM:0≤M)(hK:0≤K):0≤coronaPhiBound2 M K:=by
  unfold coronaPhiBound2;positivity

/-- Genuine pointwise U and derivative bound for the actual smooth
Koszul skew kernel, with all derivative identities discharged. -/
theorem corona_true_skew_budget (f:ι→ℂ→ℂ)(h:ℂ→ℂ){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z≠0)
    (i j:ι){z:ℂ}(hz:z∈U)(hh:AnalyticAt ℂ h z)
    (M K:ℝ)(hM:0≤M)(hK:0≤K)(hF:∀i,‖f i z‖≤M)(hInv:‖(coronaDenominator f z)⁻¹‖≤K):
    ‖coronaSkew f h i j z‖≤coronaUbound0 M K*coronaRowW f z*‖h z‖ ∧
    ‖wirtingerZ (coronaSkew f h i j) z‖≤coronaUbound1 M K*(coronaRowW f z)^2*‖h z‖+
      coronaUbound0 M K*coronaRowW f z*‖deriv h z‖:=by
  have hi:=corona_true_phi_budget f i hU hf hD hz M K hM hK hF hInv
  have hj:=corona_true_phi_budget f j hU hf hD hz M K hM hK hF hInv
  rw [coronaSkew_Z f h hU hf hD i j hz hh]
  exact corona_actual_skew_budget (coronaPhiBound0 M K) (coronaPhiBound1 M K)
    (coronaPhiBound2 M K) (coronaRowW f z) (coronaPhiBound0_nonneg hM hK)
    (coronaPhiBound1_nonneg hM hK) (coronaPhiBound2_nonneg hM hK) (coronaRowW_nonneg f z)
    (coronaPhi f i z) (coronaPhi f j z)
    (wirtingerZ (coronaPhi f i) z) (wirtingerZ (coronaPhi f j) z)
    (wirtingerBar (coronaPhi f i) z) (wirtingerBar (coronaPhi f j) z)
    (wirtingerZ (fun w=>wirtingerBar (coronaPhi f i) w) z)
    (wirtingerZ (fun w=>wirtingerBar (coronaPhi f j) w) z) (h z) (deriv h z)
    hi.1 hj.1 hi.2.1 hj.2.1 hi.2.2.1 hj.2.2.1 hi.2.2.2 hj.2.2.2
end
end R157
