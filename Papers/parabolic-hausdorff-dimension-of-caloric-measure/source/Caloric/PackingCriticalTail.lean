import Caloric.PackingMass

/-! Critical (dimension exactly n) heat potential. For all centers
split the true annulus R_{k+1}≤d<R_k into the small band below v_k
and the outer band above v_k. The actual equal-mass product law,
disjoint parabolic volumes, and dyadic integral theorem prove a
summable 2^{-nk} budget. No supercritical Frostman assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Finset

def packTailRatio (n:ℕ) : ℝ≥0∞ := (1/2:ℝ≥0∞)^n

def packTailCsmall (n:ℕ) : ℝ≥0∞ := (5:ℝ≥0∞)^(n+2)*ENNReal.ofReal (heatDecayConstant n)
def packTailClarge (n:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((5:ℝ)^(n+2)*heatDecayConstant n*(2:ℝ)^n*2)

theorem packTailRatio_lt_one {n:ℕ} (hn:0<n) : packTailRatio n<1 := by
  unfold packTailRatio
  exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'

theorem packP_R_inverse (n k:ℕ) :
    (packP n k:ℝ≥0∞)⁻¹*ENNReal.ofReal ((packR n k)^n)⁻¹=(packTailRatio n)^k := by
  have hP : (packP n k:ℝ)>0 := by exact_mod_cast packP_pos n k
  have hR : 0<(packR n k)^n := pow_pos (packR_pos n k) _
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_inv_of_pos hP,
    ←ENNReal.ofReal_mul (by positivity),←mul_inv,packP_mul_R_pow]
  unfold packTailRatio
  rw [←pow_mul,show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw [show (1/2:ℝ)=2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat];norm_num,
    ←ENNReal.ofReal_pow (by norm_num),show (1/2:ℝ)=2⁻¹ by norm_num,inv_pow]

theorem packP_spacing_cancel (n k:ℕ) :
    (packP n (k+1):ℝ)*(packV n k)^(n+2)=(packP n k:ℝ)*(packR n k)^(n+2) := by
  rw [packP_succ,packCount,packV,Nat.cast_mul,Nat.cast_pow,div_pow]
  field_simp [(show (packM n k:ℝ)≠0 by exact_mod_cast (packM_pos n k).ne')] <;> ring

theorem packSmallBand_bound {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n) :
    (∫⁻ w in ball z (packV n k) \ ball z (packR n (k+1)),
      ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n)≤
      packTailCsmall n*(packTailRatio n)^(k+1) := by
  let A:=ball z (packV n k) \ ball z (packR n (k+1))
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hR:=packR_pos n (k+1)
  have hpoint : ∀ᵐ w ∂(packMeasure n).restrict A,
      ENNReal.ofReal (heatSourceKernel z w)≤
        ENNReal.ofReal (heatDecayConstant n/(packR n (k+1))^n) := by
    filter_upwards [ae_restrict_mem hA] with w hw
    exact ENNReal.ofReal_le_ofReal (heatSource_far_bound hR (le_of_not_gt hw.2))
  calc
    _≤ENNReal.ofReal (heatDecayConstant n/(packR n (k+1))^n)*packMeasure n A := by
      refine (lintegral_mono_ae hpoint).trans_eq ?_
      simp
    _≤ENNReal.ofReal (heatDecayConstant n/(packR n (k+1))^n)*
        ((5:ℝ≥0∞)^(n+2)*(packP n (k+1):ℝ≥0∞)⁻¹) :=
      mul_le_mul_right ((measure_mono diff_subset).trans (packMeasure_ball_small hn k z)) _
    _=_ := by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (heatDecayConstant_pos n).le,←packP_R_inverse]
      unfold packTailCsmall
      ac_rfl

theorem packLargeBand_bound {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n) :
    (∫⁻ w in ball z (packR n k) \ ball z (packV n k),
      ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n)≤
      packTailClarge n*(packTailRatio n)^k := by
  let μ:=(packMeasure n).restrict (ball z (packV n k))ᶜ
  let C:=ENNReal.ofReal ((5/packV n k)^(n+2))*(packP n (k+1):ℝ≥0∞)⁻¹
  let D:=ENNReal.ofReal (heatDecayConstant n)
  have hMass : ∀ r : ℝ, 0 < r → r ≤ packR n k → μ (ball z r) ≤C*ENNReal.ofReal (r^((n+2:ℕ):ℝ)) := by
    intro r hr hR
    by_cases hv:packV n k≤r
    · exact (Measure.restrict_le_self (s:=(ball z (packV n k))ᶜ) (μ:=packMeasure n) (ball z r)).trans (packMeasure_ball_large hn k z hv)
    · have he : ball z r ∩ (ball z (packV n k))ᶜ=∅ := by
        ext w
        simp only [mem_inter_iff,mem_ball,mem_compl_iff,mem_empty_iff_false,iff_false]
        rintro ⟨h1,h2⟩
        exact h2 (h1.trans (lt_of_not_ge hv))
      rw [show μ (ball z r)=packMeasure n (ball z r ∩ (ball z (packV n k))ᶜ) from Measure.restrict_apply measurableSet_ball,he,measure_empty]
      exact zero_le
  have h := localPotential_dyadic_bound μ (fun w=>ENNReal.ofReal (heatSourceKernel z w)) z
    (packR_pos n k) n (show (n:ℝ)<((n+2:ℕ):ℝ) by push_cast;linarith)
    C D (by simp [heatSourceKernel_zero]) hMass (fun w hne=>by
      have hh:=heatSourceKernel_decay hne.symm
      unfold D
      rw [←ENNReal.ofReal_mul (heatDecayConstant_pos n).le, Real.rpow_neg (dist_nonneg),Real.rpow_natCast]
      exact ENNReal.ofReal_le_ofReal (by simpa [heatDecayConstant,div_eq_mul_inv] using hh))
  have hSplit : ((n+2:ℕ):ℝ)-(n:ℝ)=2 := by push_cast;ring
  rw [hSplit,Real.rpow_two,Real.rpow_two] at h
  have hgeo : (1-ENNReal.ofReal ((1/2:ℝ)^2))⁻¹≤2 := by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by positivity),←ENNReal.ofReal_inv_of_pos (by norm_num),←ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h' := h.trans (mul_le_mul_right hgeo _)
  have he : (∫⁻ w in ball z (packR n k),ENNReal.ofReal (heatSourceKernel z w) ∂μ)=
      ∫⁻ w in ball z (packR n k) \ ball z (packV n k),
        ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n := by
    unfold μ
    rw [Measure.restrict_restrict measurableSet_ball]
    rfl
  rw [←he]
  apply h'.trans_eq
  unfold C D packTailClarge
  rw [←packP_R_inverse]
  -- All terms finite and positive; cancel the original exact scale identity.
  have hp : (0:ℝ)<packP n (k+1) := by exact_mod_cast packP_pos n (k+1)
  have hp0 : (0:ℝ)<packP n k := by exact_mod_cast packP_pos n k
  have hv:=packV_pos n k
  have hr:=packR_pos n k
  have hD:=heatDecayConstant_pos n
  rw [←ENNReal.ofReal_natCast (packP n (k+1)),←ENNReal.ofReal_inv_of_pos hp,
    ←ENNReal.ofReal_natCast (packP n k),←ENNReal.ofReal_inv_of_pos hp0,
    show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤(5/packV n k)^(n+2)),
    ←ENNReal.ofReal_mul (by positivity : 0≤(5/packV n k)^(n+2)*(packP n (k+1):ℝ)⁻¹),
    ←ENNReal.ofReal_mul (by positivity : 0≤(5/packV n k)^(n+2)*(packP n (k+1):ℝ)⁻¹*heatDecayConstant n),
    ←ENNReal.ofReal_mul (by positivity : 0≤(5/packV n k)^(n+2)*(packP n (k+1):ℝ)⁻¹*heatDecayConstant n*((2:ℝ)^n*packR n k^2)),
    ←ENNReal.ofReal_mul (by positivity : 0≤(packP n k:ℝ)⁻¹),
    ←ENNReal.ofReal_mul (by positivity : 0≤(5:ℝ)^(n+2)*heatDecayConstant n*(2:ℝ)^n*2)]
  apply congrArg ENNReal.ofReal
  rw [div_pow,div_eq_mul_inv]
  have hc:=packP_spacing_cancel n k
  have hcancel : (packV n k^(n+2))⁻¹*(packP n (k+1):ℝ)⁻¹*(packR n k)^2 =
      (packP n k:ℝ)⁻¹*((packR n k)^n)⁻¹ := by
    rw [←mul_inv,mul_comm (packV n k^(n+2)),hc,pow_add]
    field_simp [hp0.ne',hr.ne']
  calc
    (5:ℝ)^(n+2)*(packV n k^(n+2))⁻¹*(packP n (k+1):ℝ)⁻¹*heatDecayConstant n*((2:ℝ)^n*packR n k^2)*2
      =((5:ℝ)^(n+2)*heatDecayConstant n*(2:ℝ)^n*2)*
      ((packV n k^(n+2))⁻¹*(packP n (k+1):ℝ)⁻¹*(packR n k)^2) := by ring
    _=_ := by rw [hcancel]

/-- Actual norm-small tail bound for the full heat kernel under
the exact equal-branch law, uniformly over *all* ambient centers. -/
theorem packCriticalHeatTail {n:ℕ} (hn:0<n) : CriticalHeatTail (packMeasure n) := by
  let q := packTailRatio n
  let C := packTailCsmall n+packTailClarge n
  have hq : q<1 := packTailRatio_lt_one hn
  have hC : C≠∞ := by unfold C packTailCsmall packTailClarge;finiteness
  have hAnn (k:ℕ) (z:SpaceTime n) :
      (∫⁻ w in ball z (packR n k) \ ball z (packR n (k+1)),
        ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n)≤C*q^k := by
    have hsub : ball z (packR n k) \ ball z (packR n (k+1))⊆
        (ball z (packV n k) \ ball z (packR n (k+1))) ∪
           (ball z (packR n k) \ ball z (packV n k)) := by
      intro w hw
      by_cases hh : w∈ball z (packV n k)
      · exact Or.inl ⟨hh,hw.2⟩
      · exact Or.inr ⟨hw.1,hh⟩
    calc
      _≤_ := lintegral_mono_set hsub
      _≤_ := lintegral_union_le _ _ _
      _≤packTailCsmall n*q^(k+1)+packTailClarge n*q^k :=
        add_le_add (packSmallBand_bound hn k z) (packLargeBand_bound hn k z)
      _≤C*q^k := by
        rw [add_mul]
        apply add_le_add_left
        rw [pow_succ,←mul_assoc]
        exact mul_le_of_le_one_right' hq.le
  intro ε hε
  let B := C*(1-q)⁻¹
  have hB : B≠∞ := by
    unfold B
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')
  have hT : Tendsto (fun k=>B*q^k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hB)
  have hε' : 0<ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨N,hN⟩ := (hT.eventually_lt_const hε').exists
  refine ⟨packR n N,packR_pos n N,fun z=>?_⟩
  have hsub : ball z (packR n N) \ {z}⊆
      ⋃ k:ℕ,ball z (packR n (N+k)) \ ball z (packR n (N+k+1)) := by
    intro w hw
    have hd : 0<dist w z := dist_pos.mpr (by simpa using hw.2)
    have hsmall := (packR_tendsto_zero n).comp (tendsto_add_atTop_nat N)
    have hx : ∃ k:ℕ, packR n (N+k)≤dist w z :=
      by
        simpa [Function.comp_def,Nat.add_comm] using ((hsmall.eventually_lt_const hd).mono (fun _ hh=>hh.le)).exists
    let k:=Nat.find hx
    have hk:=Nat.find_spec hx
    have hk0 : 0<k := by
      by_contra! hc
      have hzero : k=0 := by omega
      have hh : dist w z<packR n N := hw.1
      change packR n (N+k)≤dist w z at hk
      rw [hzero,Nat.add_zero] at hk
      exact hh.not_ge hk
    have hprev : dist w z<packR n (N+(k-1)) := by
      by_contra! hh
      exact (not_le_of_gt (show k-1<k by omega)) (Nat.find_min' hx hh)
    refine mem_iUnion.mpr ⟨k-1,hprev,?_⟩
    change ¬dist w z<packR n (N+(k-1)+1)
    rw [show N+(k-1)+1=N+k by omega]
    exact not_lt_of_ge hk
  have he : ball z (packR n N)=(ball z (packR n N) \ {z}) ∪ {z} := by
    ext w;by_cases h:w=z <;> simp [h,packR_pos n N]
  rw [he]
  calc
    _≤(∫⁻ w in ball z (packR n N) \ {z},ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n)+
      (∫⁻ w in {z},ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n) := lintegral_union_le _ _ _
    _=∫⁻ w in ball z (packR n N) \ {z},ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n := by
      rw [lintegral_singleton,heatSourceKernel_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
    _≤_ := lintegral_mono_set hsub
    _≤∑' k:ℕ,∫⁻ w in ball z (packR n (N+k)) \ ball z (packR n (N+k+1)),
      ENNReal.ofReal (heatSourceKernel z w) ∂packMeasure n := lintegral_iUnion_le _ _
    _≤∑' k:ℕ,C*q^(N+k) := ENNReal.tsum_le_tsum (fun k=>hAnn (N+k) z)
    _=B*q^N := by simp_rw [pow_add,←mul_assoc];rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric];unfold B;ac_rfl
    _≤ENNReal.ofReal ε := hN.le

end Caloric.Actual
