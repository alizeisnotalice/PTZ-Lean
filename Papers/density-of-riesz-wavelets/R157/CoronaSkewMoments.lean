import R157.CoronaActualProductMoments
import R157.CoronaSkewEnergy
import R157.CoronaRowEnergy
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate lp BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {n:ℕ}

lemma corona_conj_contDiffOn {F:ℂ→ℂ}{s:Set ℂ}(hF:ContDiffOn ℝ 1 F s):
    ContDiffOn ℝ 1 (fun z=>conj (F z)) s:=by
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hF

lemma corona_analytic_real_contDiffOn {F:ℂ→ℂ}{s:Set ℂ}(hF:AnalyticOnNhd ℂ F s):
    ContDiffOn ℝ 1 F s:=
  (show AnalyticOnNhd ℝ F s from hF.restrictScalars).contDiffOn_of_completeSpace

lemma corona_phi_contDiffOn {R:ℝ}(f:Fin n→ℂ→ℂ)
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0):
    ∀i,ContDiffOn ℝ 1 (coronaPhi f i) (ball 0 R):=by
  have hS:ContDiffOn ℝ 1 (coronaDenominator f) (ball 0 R):=by
    unfold coronaDenominator
    apply ContDiffOn.sum
    intro i hi
    exact (corona_analytic_real_contDiffOn (hf i)).mul
      (corona_conj_contDiffOn (corona_analytic_real_contDiffOn (hf i)))
  intro i
  exact (corona_conj_contDiffOn (corona_analytic_real_contDiffOn (hf i))).mul (hS.inv hD)

lemma corona_phiBar_contDiffOn {R:ℝ}(f:Fin n→ℂ→ℂ)
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0):
    ∀i,ContDiffOn ℝ 1 (wirtingerBar (coronaPhi f i)) (ball 0 R):=by
  have hF:∀i,ContDiffOn ℝ 1 (f i) (ball 0 R):=fun i=>corona_analytic_real_contDiffOn (hf i)
  have hFd:∀i,ContDiffOn ℝ 1 (deriv (f i)) (ball 0 R):=fun i=>corona_analytic_real_contDiffOn (hf i).deriv
  have hS:ContDiffOn ℝ 1 (coronaDenominator f) (ball 0 R):=by
    unfold coronaDenominator
    exact ContDiffOn.sum (fun i _=>(hF i).mul (corona_conj_contDiffOn (hF i)))
  have hB:ContDiffOn ℝ 1 (coronaDenBar f) (ball 0 R):=by
    unfold coronaDenBar
    exact ContDiffOn.sum (fun i _=>(hF i).mul (corona_conj_contDiffOn (hFd i)))
  have hI:=hS.inv hD
  intro i
  have H:ContDiffOn ℝ 1 (coronaPhiBarFormula f i) (ball 0 R):=
    ((corona_conj_contDiffOn (hFd i)).mul hI).sub
      (((corona_conj_contDiffOn (hF i)).mul (hI.pow 2)).mul hB)
  apply H.congr
  intro z hz
  exact coronaPhi_Bar f i (fun j=>(hf j z hz).differentiableAt) (hD z hz)

lemma corona_skew_contDiffOn {R:ℝ}(f:Fin n→ℂ→ℂ)(h:ℂ→ℂ)
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hh:AnalyticOnNhd ℂ h (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0)(i j:Fin n):
    ContDiffOn ℝ 1 (coronaSkew f h i j) (ball 0 R):=
  (((corona_phi_contDiffOn f hf hD i).mul (corona_phiBar_contDiffOn f hf hD j)).sub
    ((corona_phi_contDiffOn f hf hD j).mul (corona_phiBar_contDiffOn f hf hD i))).mul
      (corona_analytic_real_contDiffOn hh)

def coronaCorrectionC (n:ℕ)(M K:ℝ):ℝ:=
  let E:=4*(n:ℝ)^2*M^2
  2*coronaUbound0 M K*(E+1)+coronaUbound1 M K*E
lemma coronaCorrectionC_nonneg (n:ℕ){M K:ℝ}(hM:0≤M)(hK:0≤K):
    0≤coronaCorrectionC n M K:=by
  unfold coronaCorrectionC coronaUbound0 coronaUbound1
  have h0:=coronaPhiBound0_nonneg hM hK
  have h1:=coronaPhiBound1_nonneg hM hK
  have h2:=coronaPhiBound2_nonneg hM hK
  positivity

/-- Actual normalized disk skew duality, fully specialized to the true
analytic f/h/q and their actual derivatives, with explicit finite
constant independent of the polynomial degrees and radial contraction. -/
theorem corona_actual_normalized_skew {R:ℝ}(hR:1<R)(f:Fin n→ℂ→ℂ)
    (h q:ℂ→ℂ)(hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hh:AnalyticOnNhd ℂ h (ball 0 R))(hq:AnalyticOnNhd ℂ q (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0)
    (M K:ℝ)(hM:0≤M)(hK:0≤K)
    (hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M)
    (hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator f z)⁻¹‖≤K)
    (hHnorm:circleAverage (fun z=>‖h z‖^2) 0 1≤1)
    (hQnorm:circleAverage (fun z=>‖q z‖^2) 0 1≤1)
    (i j:Fin n):
    ‖coronaDiskIntegral (fun z=>coronaSkew f h i j z*q z)‖≤coronaCorrectionC n M K:=by
  let E:=4*(n:ℝ)^2*M^2
  let c0:=coronaUbound0 M K
  let c1:=coronaUbound1 M K
  have h0:=coronaPhiBound0_nonneg hM hK
  have h1:=coronaPhiBound1_nonneg hM hK
  have h2:=coronaPhiBound2_nonneg hM hK
  have hc0:0≤c0:=by unfold c0 coronaUbound0;positivity
  have hc1:0≤c1:=by unfold c1 coronaUbound1;positivity
  have hE:0≤E:=by unfold E;positivity
  have hsub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hWC:ContinuousOn (coronaRowW f) (closedBall 0 1):=
    continuousOn_finsetSum _ (fun i _=>((hf i).deriv.continuousOn.mono hsub).norm)
  have hBudget:∀z∈closedBall (0:ℂ) 1,
     ‖coronaSkew f h i j z‖≤c0*coronaRowW f z*‖h z‖∧
     ‖wirtingerZ (coronaSkew f h i j) z‖≤c1*(coronaRowW f z)^2*‖h z‖+
       c0*coronaRowW f z*‖deriv h z‖:=
    fun z hz=>corona_true_skew_budget f h isOpen_ball hf hD i j (hsub hz) (hh z (hsub hz)) M K
      hM hK (fun k=>hF k z hz) (hInv z hz)
  have hH:=corona_analytic_weighted_energy hR hh
  have hQ:=corona_analytic_weighted_energy hR hq
  have hWH:coronaWeightedReal (fun z=>(coronaRowW f z*‖h z‖)^2)≤E:=
    (corona_actual_row_energy hR f hf hh M hM hF).trans
      (mul_le_of_le_one_right hE hHnorm)
  have hWQ:coronaWeightedReal (fun z=>(coronaRowW f z*‖q z‖)^2)≤E:=
    (corona_actual_row_energy hR f hf hq M hM hF).trans
      (mul_le_of_le_one_right hE hQnorm)
  exact corona_skew_test_energy hR (coronaRowW f) c0 c1 E hc0 hc1 hE
    (corona_skew_contDiffOn f h hf hh hD i j) hh hq hWC
    (fun z _=>coronaRowW_nonneg f z) (fun z hz=>(hBudget z hz).1)
    (fun z hz=>(hBudget z hz).2) (hQ.1.trans hQnorm) (hH.2.trans hHnorm)
    (hQ.2.trans hQnorm) hWH hWQ

/-- Exact Parseval for an arbitrary finite polynomial index set
(obtained from the proved initial-degree Parseval and its true zero
extension). -/
lemma corona_finite_polynomial_energy (s:Finset ℕ)(c:ℕ→ℂ):
    circleAverage (fun z=>‖∑i∈s,c i*z^i‖^2) 0 1=∑i∈s,‖c i‖^2:=by
  classical
  let N:=s.sup id+1
  have hSub:s⊆Finset.range N:=by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
  let a:=fun j=>if j∈s then c j else 0
  have hPoly:∀z:ℂ,hardyPolynomial a N z=∑i∈s,c i*z^i:=by
    intro z
    unfold hardyPolynomial
    rw [←Finset.sum_subset hSub (fun i hi hnot=>by simp [a,hnot])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a,hi]
  have H:=hardyPolynomial_radial_parseval a N (by norm_num:0<(1:ℝ))
  simp_rw [hPoly] at H
  simp only [one_pow,mul_one] at H
  rw [H]
  rw [←Finset.sum_subset hSub (fun i hi hnot=>by simp [a,hnot])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [a,hi]

/-- Genuine square-summable negative correction moments obtained via
the actual finite duality bound. This is the remaining quantitative
analytic core before the actual Fourier skew cancellation. -/
theorem corona_actual_skew_moment_seq {R:ℝ}(hR:1<R)(f:Fin n→ℂ→ℂ)(h:ℂ→ℂ)
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))(hh:AnalyticOnNhd ℂ h (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0)(M K:ℝ)(hM:0≤M)(hK:0≤K)
    (hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M)
    (hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator f z)⁻¹‖≤K)
    (hHnorm:circleAverage (fun z=>‖h z‖^2) 0 1≤1)(i j:Fin n):
    ∃b:CoronaHardySeq,(∀k,b k=coronaDiskIntegral (fun z=>coronaSkew f h i j z*z^k))∧
      ‖b‖≤coronaCorrectionC n M K:=by
  let u:=coronaSkew f h i j
  have hU:ContinuousOn u (closedBall 0 1):=
    (corona_skew_contDiffOn f h hf hh hD i j).continuousOn.mono (closedBall_subset_ball hR)
  apply coronaFiniteDualToLp _ _ (coronaCorrectionC_nonneg n hM hK)
  intro s c
  let T:ℝ:=Real.sqrt (∑k∈s,‖c k‖^2)
  have hT:0≤T:=Real.sqrt_nonneg _
  have hT2:T^2=∑k∈s,‖c k‖^2:=Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  by_cases h0:T=0
  · have hZ:∀k∈s,c k=0:=by
      intro k hk
      have H:‖c k‖^2≤∑j∈s,‖c j‖^2:=Finset.single_le_sum (f:=fun j=>‖c j‖^2) (fun j _=>sq_nonneg _) hk
      rw [←hT2,h0,zero_pow (by norm_num)] at H
      exact norm_eq_zero.mp (by nlinarith)
    have H:(∑k∈s,c k*coronaDiskIntegral (fun z=>u z*z^k))=0:=
      Finset.sum_eq_zero (fun k hk=>by rw [hZ k hk,zero_mul])
    change ‖∑k∈s,c k*coronaDiskIntegral (fun z=>u z*z^k)‖≤coronaCorrectionC n M K*T
    rw [H,h0,norm_zero,mul_zero]
  · have hTp:0<T:=lt_of_le_of_ne hT (Ne.symm h0)
    let q:=fun z:ℂ=>∑k∈s,((T:ℂ)⁻¹*c k)*z^k
    have hQ:AnalyticOnNhd ℂ q (ball 0 R):=
      Finset.analyticOnNhd_fun_sum s (fun k _=>analyticOnNhd_const.mul (analyticOnNhd_id.pow k))
    have hQnorm:circleAverage (fun z=>‖q z‖^2) 0 1=1:=by
      rw [show (fun z=>‖q z‖^2)=(fun z=>‖∑k∈s,((T:ℂ)⁻¹*c k)*z^k‖^2) from rfl,
        corona_finite_polynomial_energy]
      simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT,mul_pow,←Finset.mul_sum,←hT2]
      field_simp
    have hBound:=corona_actual_normalized_skew hR f h q hf hh hQ hD M K hM hK hF hInv hHnorm
      hQnorm.le i j
    change ‖coronaDiskIntegral (fun z=>u z*q z)‖≤_ at hBound
    have hInt:coronaDiskIntegral (fun z=>u z*q z)=
        (T:ℂ)⁻¹*∑k∈s,c k*coronaDiskIntegral (fun z=>u z*z^k):=by
      have hE:(fun z=>u z*q z)=(fun z=>∑k∈s,((T:ℂ)⁻¹*c k)*(u z*z^k)):=by
        funext z;unfold q;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k hk;ring
      have hCsum:∀k∈s,ContinuousOn (fun z:ℂ=>((T:ℂ)⁻¹*c k)*(u z*z^k)) (closedBall 0 1):=
        fun k _=>continuousOn_const.mul (hU.mul (continuousOn_id.pow k))
      rw [hE,coronaDiskIntegral_finite_sum s _ hCsum]
      simp_rw [coronaDiskIntegral_mul_const,mul_assoc,Finset.mul_sum]
    rw [hInt,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT,←div_eq_inv_mul] at hBound
    exact (div_le_iff₀ hTp).1 hBound
end
end R157
