import R427.GramDomination
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 3000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def rowCoeffVector (F : ℂ→(E→L[ℂ] ℂ)) (n : ℕ) : E := rowRieszMap (actualRowCoeff F n)
lemma rowCoeffVector_norm (F : ℂ→(E→L[ℂ] ℂ)) (n : ℕ) :
    ‖rowCoeffVector F n‖=‖actualRowCoeff F n‖ := rowRiesz_norm _
lemma rowCoeffVector_taylor {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk) (n : ℕ) :
    vectorTaylorCoeff (analyticReverseRiesz F) n=rowCoeffVector F n := by
  apply ext_inner_left ℂ
  intro u
  let L := innerSL ℂ u
  have H (z : ℂ) (hz : z∈unitDisk) :=
    L.hasSum (rowRieszCoeff_hasSum hF hz)
  have H' (z : ℂ) (hz : z∈unitDisk) :=
    L.hasSum (vector_taylor_hasSum (analyticReverseRiesz_diff hF) hz)
  have he := scalar_series_unique (fun k=>L (vectorTaylorCoeff (analyticReverseRiesz F) k))
    (fun k=>L (rowCoeffVector F k)) (fun z=>L (analyticReverseRiesz F z)) ?_ ?_
  · exact congrFun he n
  · intro z hz
    simpa [map_smul,smul_eq_mul,mul_comm] using H' z hz
  · intro z hz
    simpa [rowCoeffVector,map_smul,smul_eq_mul,mul_comm] using H z hz

lemma general_row_weight_sum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hbound : ∀ z∈unitDisk,‖F z‖≤1) : Summable (radialWeights F) ∧ ∑' n,radialWeights F n≤1 := by
  have H := bounded_vector_coeff_energy (analyticReverseRiesz_diff hF) (M:=1) (by norm_num) (fun z hz=>by
    rw [analyticReverseRiesz,rowRiesz_norm]
    exact hbound _ ((mem_unitDisk_iff _).2 (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp hz)))
  simpa only [rowCoeffVector_taylor hF,rowCoeffVector_norm,radialWeights,one_pow] using H

def weightedBasis (w : ℕ→ℝ) (n : ℕ) : L2Seq ℂ := lp.single 2 n (Real.sqrt (w n):ℂ)
lemma weightedBasis_combination_apply (w : ℕ→ℝ) (a : ℕ→₀ℂ) (i : ℕ) :
    (Finsupp.linearCombination ℂ (weightedBasis w) a : L2Seq ℂ) i=a i*(Real.sqrt (w i):ℂ) := by
  rw [Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp_rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,weightedBasis,lp.single_apply,Pi.single_apply]
  by_cases hi : i∈a.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hne; simp [Ne.symm hne]
    · exact fun H=>(H hi).elim
  · rw [Finsupp.not_mem_support_iff.mp hi,zero_mul,Finset.sum_eq_zero]
    intro j hj
    simp [show i≠j by intro h; subst j; exact hi hj]
lemma weightedBasis_combination_norm (w : ℕ→ℝ) (hw : ∀ n,0≤w n) (a : ℕ→₀ℂ) :
    ‖Finsupp.linearCombination ℂ (weightedBasis w) a‖^2=∑ i∈a.support,w i*‖a i‖^2 := by
  rw [l2Seq_norm_sq]
  simp_rw [weightedBasis_combination_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (hw _)]
  rw [tsum_eq_sum (s:=a.support)]
  · apply sum_congr rfl
    intro i _
    ring
  · intro i hi
    rw [Finsupp.not_mem_support_iff.mp hi,norm_zero]
    simp

/-- Two-sided finite coefficient Riesz inequalities, including zero
coefficients; all finite scalar sequences are quantified. -/
def ActualCoeffRiesz (F : ℂ→(E→L[ℂ] ℂ)) (c K : ℝ) : Prop :=
  ∀ a : ℕ→₀ℂ,
    c*(∑ i∈a.support,radialWeights F i*‖a i‖^2)≤‖Finsupp.linearCombination ℂ (rowCoeffVector F) a‖^2 ∧
    ‖Finsupp.linearCombination ℂ (rowCoeffVector F) a‖^2≤K*(∑ i∈a.support,radialWeights F i*‖a i‖^2)

lemma row_weighted_receiver {F : ℂ→(E→L[ℂ] ℂ)} {c K : ℝ} (hc : 0<c) (hR : ActualCoeffRiesz F c K) :
    ∃ T : E→L[ℂ] L2Seq ℂ, ‖T‖≤(Real.sqrt c)⁻¹ ∧ ∀ n,T (rowCoeffVector F n)=weightedBasis (radialWeights F) n := by
  apply exists_bounded_linear_of_combination _ _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  intro a
  have H := (hR a).1
  rw [← weightedBasis_combination_norm (radialWeights F) (fun _=>sq_nonneg _) a] at H
  rw [← Real.sq_sqrt hc.le,← mul_pow] at H
  have hH : Real.sqrt c*‖Finsupp.linearCombination ℂ (weightedBasis (radialWeights F)) a‖≤
      ‖Finsupp.linearCombination ℂ (rowCoeffVector F) a‖ := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg (Finsupp.linearCombination ℂ (weightedBasis (radialWeights F)) a)),
      norm_nonneg (Finsupp.linearCombination ℂ (rowCoeffVector F) a)]
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hc)).2 (by nlinarith)

lemma rowRiesz_upper_profile {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    {c K : ℝ} (hK : 0≤K) (hR : ActualCoeffRiesz F c K) (hw : Summable (radialWeights F))
    {z : ℂ} (hz : z∈unitDisk) : ‖F z‖^2≤K*radialProfile (radialWeights F) ‖z‖ := by
  have hz' : conj z∈unitDisk := (mem_unitDisk_iff _).2
    (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp hz)
  have hfin : ∀ N : ℕ, ‖∑ n∈range N,(conj z)^n • rowCoeffVector F n‖^2≤
      K*∑ n∈range N,radialWeights F n*‖z‖^(2*n) := by
    intro N
    let a := Finsupp.onFinset (range N) (fun n=>if n < N then (conj z)^n else 0) (by
      intro n hn; by_contra h; exact hn (if_neg (by simpa using h)))
    have H := (hR a).2
    have ha : ∀ n ∈ range N,a n=(conj z)^n := by intro n hn; simp [a,mem_range.mp hn]
    have hs : a.support⊆range N := Finsupp.support_onFinset_subset
    have hL : Finsupp.linearCombination ℂ (rowCoeffVector F) a = ∑ n∈range N,(conj z)^n • rowCoeffVector F n := by
      rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset a hs _ (by simp)]
      exact sum_congr rfl (fun n hn=>by rw [ha n hn])
    rw [hL] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
    apply sum_congr rfl
    intro n hn
    rw [ha n hn,norm_pow,Complex.norm_conj,pow_mul]
    unfold radialWeights
    ring
  have H := (rowRieszCoeff_hasSum hF hz').tendsto_sum_nat.norm.pow 2
  have hS : Summable (fun n=>radialWeights F n*‖z‖^(2*n)) := hw.of_nonneg_of_le
    (fun _=>by unfold radialWeights; positivity)
    (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (le_of_lt ((mem_unitDisk_iff _).mp hz))))
  have H' := hS.tendsto_sum_tsum_nat.const_mul K
  have Hlim := le_of_tendsto_of_tendsto H H' (Eventually.of_forall hfin)
  change ‖analyticReverseRiesz F (conj z)‖^2≤_ at Hlim
  rw [analyticReverseRiesz,starRingEnd_self_apply,rowRiesz_norm] at Hlim
  exact Hlim

lemma receiver_coeff_eval {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (T : E→L[ℂ] L2Seq ℂ) (hT : ∀ n,T (rowCoeffVector F n)=weightedBasis (radialWeights F) n)
    {z : ℂ} (hz : z∈unitDisk) (i : ℕ) :
    T ((F z).adjoint 1) i=(conj z)^i*(Real.sqrt (radialWeights F i):ℂ) := by
  have hz' : conj z∈unitDisk := (mem_unitDisk_iff _).2
    (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp hz)
  have H := ((l2Projection i).comp T).hasSum (rowRieszCoeff_hasSum hF hz')
  have H' := hasSum_ite_eq i ((conj z)^i*(Real.sqrt (radialWeights F i):ℂ))
  have he : ∀ n : ℕ,(if n=i then (conj z)^i*(Real.sqrt (radialWeights F i):ℂ) else 0)=
      ((l2Projection i).comp T) ((conj z)^n • rowCoeffVector F n) := by
    intro n
    rw [map_smul,ContinuousLinearMap.comp_apply,hT,l2Projection_apply,weightedBasis,lp.single_apply,Pi.single_apply,smul_eq_mul]
    by_cases h : n=i
    · subst n; simp
    · simp [h,Ne.symm h]
  have hh := H.unique (H'.congr_fun (fun n=>(he n).symm))
  simpa [analyticReverseRiesz] using hh

/-- Full actual Riesz-profile extension in §6. Uses the exact coefficient
receiver and constructive scalar Leech, not an assumed corona theorem. -/
theorem paper_riesz_profile_bound {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hFbound : ∀ z∈unitDisk,‖F z‖≤1)
    {c K : ℝ} (hc : 0<c) (hK : 0<K) (hR : ActualCoeffRiesz F c K)
    {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk) (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17*K/Real.sqrt c) ∧ ∀ z∈unitDisk,F z (G z)=τ z := by
  let w := radialWeights F
  obtain ⟨hws,htotal⟩ := general_row_weight_sum hF hFbound
  obtain ⟨T,hT,hbasis⟩ := row_weighted_receiver hc hR
  let F0 := fun z=>(F z).comp T.adjoint
  let τ0 := fun z=>((K:ℂ)⁻¹)*τ z
  have hτ0 : DifferentiableOn ℂ τ0 unitDisk := (differentiableOn_const _).mul hτ
  have hgate0 : ∀ z∈unitDisk,‖τ0 z‖≤ radialProfile w ‖z‖ := by
    intro z hz
    rw [show ‖τ0 z‖=‖τ z‖/K by simp [τ0,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]; ring]
    apply (div_le_iff₀ hK).2
    rw [mul_comm]
    exact (hgate z hz).trans (rowRiesz_upper_profile hF hK.le hR hws hz)
  have hprof : ∀ i j : unitDisk,F0 i.1 ((F0 j.1).adjoint 1)=∑' n,(w n:ℂ)*diskCross i j^n := by
    intro i j
    have hinner : F0 i.1 ((F0 j.1).adjoint 1)=inner ℂ ((F0 i.1).adjoint 1) ((F0 j.1).adjoint 1) := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [RCLike.inner_apply]
    rw [hinner,lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    have he (x : unitDisk) : (F0 x.1).adjoint 1 n=(conj x.1)^n*(Real.sqrt (w n):ℂ) := by
      unfold F0
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply]
      exact receiver_coeff_eval hF T hbasis x.prop n
    rw [he i,he j,RCLike.inner_apply,map_mul,map_pow,starRingEnd_self_apply,Complex.conj_ofReal]
    unfold diskCross
    rw [mul_pow]
    have hs : (Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ)=(w n:ℂ) := by
      rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (show 0≤w n from sq_nonneg _)]
    linear_combination (i.1^n*(conj j.1)^n)*hs
  obtain ⟨G0,hG0,hn,hEq⟩ := actual_radial_profile_factorization F0 hτ0 w (fun n=>sq_nonneg _) hws htotal hgate0 hprof
  refine ⟨fun z=>(K:ℂ) • T.adjoint (G0 z),((T.adjoint).differentiable.comp_differentiableOn hG0).const_smul _,?_,?_⟩
  · intro z hz
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
    have ht := T.adjoint.le_opNorm (G0 z)
    rw [ContinuousLinearMap.adjoint.norm_map] at ht
    exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul hT (hn z hz) (norm_nonneg _) (by positivity))) hK.le).trans_eq (by ring)
  · intro z hz
    rw [map_smul,smul_eq_mul]
    have H := hEq z hz
    change F z (T.adjoint (G0 z))=(K:ℂ)⁻¹*τ z at H
    rw [H,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hK),one_mul]

end
end R427
