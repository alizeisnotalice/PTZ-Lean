import R157.HardyExtremizer
import R157.HardyHurwitzViaJensen
namespace R157
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology lp InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 1200000

def hardyMonomial (j:ℕ):ScalarHardy:=lp.single 2 j 1
def HardyZeroFree (a:ScalarHardy):Prop:=∀z∈ball (0:ℂ) 1,hardyScalarFun a z ≠ 0
def hardyCoeffSet (j:ℕ):Set ℝ:={t|∃a:ScalarHardy,‖a‖ ≤ 1 ∧ HardyZeroFree a ∧ t=‖a j‖}
def hardyCoeffSup (j:ℕ):ℝ:=sSup (hardyCoeffSet j)

lemma hardyMonomial_norm (j:ℕ):‖hardyMonomial j‖=1:=by
  simp [hardyMonomial,lp.norm_single (by norm_num:(0:ℝ≥0∞)<2)]
lemma hardyMonomial_fun (j:ℕ)(z:ℂ):hardyScalarFun (hardyMonomial j) z=z^j:=by
  rw [hardyScalar_tsum,tsum_eq_single j]
  · simp [hardyMonomial,lp.single_apply]
  · intro k hk
    simp [hardyMonomial,lp.single_apply,hk]

lemma hardyScalar_smul (a:ScalarHardy)(c:ℂ){z:ℂ}(hz:‖z‖<1):
    hardyScalarFun (c•a) z=c*hardyScalarFun a z:=by
  simp only [hardyScalar_tsum,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

lemma hardyZeroFree_smul {a:ScalarHardy}(ha:HardyZeroFree a){c:ℂ}(hc:c ≠ 0):
    HardyZeroFree (c•a):=by
  intro z hz
  rw [hardyScalar_smul a c (by simpa [Metric.mem_ball,dist_zero_right] using hz)]
  exact mul_ne_zero hc (ha z hz)

lemma hardyCoeffSet_nonempty (j:ℕ):(hardyCoeffSet j).Nonempty:=by
  let a:=hardyMonomial 0
  refine ⟨‖a j‖,a,(hardyMonomial_norm 0).le,?_ ,rfl⟩
  intro z hz
  simp [a,hardyMonomial_fun]
lemma hardyCoeffSet_bdd (j:ℕ):BddAbove (hardyCoeffSet j):=by
  refine ⟨1,?_⟩
  rintro t ⟨a,ha,hz,ht⟩
  rw [ht]
  exact (hardyScalar_coeff_bound a j).trans ha
lemma hardyCoeffSup_le_one (j:ℕ):hardyCoeffSup j ≤ 1:=
  csSup_le (hardyCoeffSet_nonempty j) (fun t ⟨a,ha,hz,ht⟩=>ht.symm ▸ (hardyScalar_coeff_bound a j).trans ha)
lemma hardyCoeff_le_sup (j:ℕ)(a:ScalarHardy)(ha:‖a‖ ≤ 1)(hz:HardyZeroFree a):
    ‖a j‖ ≤ hardyCoeffSup j:=le_csSup (hardyCoeffSet_bdd j) ⟨a,ha,hz,rfl⟩

/-- Rotate the chosen coefficient into a nonnegative real (the norm and
zero-free condition remain unchanged). -/
lemma hardyScalar_phase (a:ScalarHardy)(j:ℕ)(hj:a j ≠ 0):
    ∃b:ScalarHardy,‖b‖=‖a‖ ∧ b j=(‖a j‖:ℂ) ∧ (HardyZeroFree a→HardyZeroFree b):=by
  let c:ℂ:=conj (a j)/(‖a j‖:ℂ)
  have hn:0<‖a j‖:=norm_pos_iff.mpr hj
  have hNc:‖c‖=1:=by
    rw [show c=conj (a j)/(‖a j‖:ℂ) by rfl,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
  have hC:c ≠ 0:=by intro h;rw [h,norm_zero] at hNc;norm_num at hNc
  refine ⟨c•a,by rw [norm_smul,hNc,one_mul],?_ ,fun H=>hardyZeroFree_smul H hC⟩
  change c*a j=(‖a j‖:ℂ)
  unfold c
  rw [div_mul_eq_mul_div,Complex.conj_mul']
  field_simp [show (‖a j‖:ℂ) ≠ 0 by exact_mod_cast hn.ne']

lemma hardyScalar_distance_sq (j:ℕ)(a:ScalarHardy):
    ‖hardyMonomial j-a‖^2=1+‖a‖^2-2*(a j).re:=by
  rw [norm_sub_sq (𝕜:=ℂ),hardyMonomial_norm]
  rw [hardyMonomial,lp.inner_single_left]
  simp
  ring

/-- Strict exclusion of the top coefficient 1 is a genuine consequence
of Hurwitz, without any assumed weak compactness or extremizer. -/
theorem hardyCoeffSup_lt_one (j:ℕ)(hj:0<j):hardyCoeffSup j<1:=by
  by_contra! H
  have hSup:hardyCoeffSup j=1:=le_antisymm (hardyCoeffSup_le_one j) H
  have hA:∀n:ℕ,∃a:ScalarHardy,‖a‖ ≤ 1 ∧ HardyZeroFree a ∧ hardyNearOne n<‖a j‖:=by
    intro n
    obtain ⟨t,⟨a,ha,hz,ht⟩,hlt⟩:=exists_lt_of_lt_csSup (hardyCoeffSet_nonempty j)
      (show hardyNearOne n<hardyCoeffSup j by rw [hSup];exact hardyNearOne_lt n)
    exact ⟨a,ha,hz,ht ▸ hlt⟩
  choose a ha hZ hC using hA
  have hB:∀n:ℕ,∃b:ScalarHardy,‖b‖ ≤ 1 ∧ HardyZeroFree b ∧ b j=(‖a n j‖:ℂ):=by
    intro n
    have hn:a n j ≠ 0:=norm_pos_iff.mp ((hardyNearOne_pos n).trans (hC n))
    obtain ⟨b,hb,hbj,hz⟩:=hardyScalar_phase (a n) j hn
    exact ⟨b,hb.trans_le (ha n),hz (hZ n),hbj⟩
  choose b hb hBz hbJ using hB
  have hBound:∀n,‖hardyMonomial j-b n‖^2 ≤ 2*(1-hardyNearOne n):=by
    intro n
    rw [hardyScalar_distance_sq,hbJ,Complex.ofReal_re]
    nlinarith [norm_nonneg (b n),hb n,hC n]
  have hL:Tendsto (fun n=>2*(1-hardyNearOne n)) atTop (𝓝 0):=by
    convert tendsto_const_nhds.mul (tendsto_const_nhds.sub hardyNearOne_tendsto) using 1 <;> norm_num
  have hT:Tendsto b atTop (𝓝 (hardyMonomial j)):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hL.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    rw [dist_comm,dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ((hBound n).trans_lt hn)
  have hU:=hardyScalar_norm_to_locallyUniform hT
  have hHur:=actual_hurwitz_zero_free isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
    (fun n=>hardyScalar_analytic (b n)) (hardyScalar_analytic (hardyMonomial j)) hBz hU
  rcases hHur with h0|hZ'
  · have hHalf:((1/2:ℂ))∈ball (0:ℂ) 1:=by norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    have h:=h0 hHalf
    rw [hardyMonomial_fun] at h
    exact pow_ne_zero _ (by norm_num:(1/2:ℂ) ≠ 0) h
  · have h:=hZ' 0 (mem_ball_self zero_lt_one)
    rw [hardyMonomial_fun,zero_pow hj.ne'] at h
    exact h rfl

lemma hardyCoeffSup_pos (j:ℕ)(hj:0<j):0<hardyCoeffSup j:=by
  let f:ℂ→ℂ:=fun z=>(1+z^j)/2
  have hA:AnalyticOnNhd ℂ f (ball 0 1):=by intro z hz;unfold f;fun_prop
  have hZ:∀z∈ball (0:ℂ) 1,f z ≠ 0:=by
    intro z hz
    have hN:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    intro he
    have hP:z^j= -1:=by unfold f at he;linear_combination 2*he
    have h:‖z^j‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hN hj.ne'
    rw [hP,norm_neg,norm_one] at h
    exact (lt_irrefl 1) h
  let a:ScalarHardy:=(1/2:ℂ)•(hardyMonomial 0+hardyMonomial j)
  have hNorm:‖a‖ ≤ 1:=by
    unfold a
    rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq ?_
    rw [hardyMonomial_norm,hardyMonomial_norm];ring
  have hEq:∀z∈ball (0:ℂ) 1,hardyScalarFun a z=f z:=by
    intro z hz
    have hN:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    unfold a
    rw [hardyScalar_smul _ _ hN,hardyScalar_tsum]
    simp only [lp.coeFn_add,Pi.add_apply,add_mul]
    rw [(hardyScalar_actual_summable (hardyMonomial 0) hN).tsum_add
      (hardyScalar_actual_summable (hardyMonomial j) hN)]
    rw [←hardyScalar_tsum,←hardyScalar_tsum,hardyMonomial_fun,hardyMonomial_fun,pow_zero]
    unfold f;ring
  have hAz:HardyZeroFree a:=by intro z hz;rw [hEq z hz];exact hZ z hz
  have hJ:a j=1/2:=by
    change (1/2:ℂ)*(hardyMonomial 0 j+hardyMonomial j j)=_
    rw [hardyMonomial,hardyMonomial,lp.single_apply,lp.single_apply]
    simp [hj.ne',Ne.symm hj.ne']
  have hC:‖a j‖=(1/2:ℝ):=by rw [hJ];norm_num [norm_div]
  have hS:=hardyCoeff_le_sup j a hNorm hAz
  rw [hC] at hS
  linarith

theorem hardyCoeffSup_one_exact:hardyCoeffSup 1=Real.sqrt (2/Real.exp 1):=by
  obtain ⟨hBound,a,hA,hZ,hEq⟩:=actual_zero_free_Hardy_first_coefficient
  apply le_antisymm
  · exact csSup_le (hardyCoeffSet_nonempty 1) (fun t ⟨b,hB,hBZ,ht⟩=>ht.symm ▸ hBound b hB hBZ)
  · rw [←hEq]
    exact hardyCoeff_le_sup 1 a hA hZ
end
end R157
