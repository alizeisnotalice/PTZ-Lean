import R356.ActualGaussianGoodEvent
import R356.ActualZonal
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def badGaussian {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (A:Finset (UnitSphere d)) (s:ℝ):Set (Space n):=
  ⋃ u∈A,{g|s < |randomHarmonic b g u.1|}

lemma badGaussian_measure {d k n:ℕ} [Fact (0 < d)] (hd:2 ≤ d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (A:Finset (UnitSphere d)) {s:ℝ} (hs:0 < s):
    (gaussCoeff n).real (badGaussian b A s) ≤ 2*(A.card:ℝ)*Real.exp (-s^2/2):=by
  letI:=gaussCoeff_probability n
  have hn:0 < n:=by simpa using harmBasis_card_pos hd b
  unfold badGaussian
  calc
    _≤∑ u∈A,(gaussCoeff n).real {g|s < |randomHarmonic b g u.1|}:=measureReal_biUnion_finset_le _ _
    _≤∑ u∈A,2*Real.exp (-(s^2)/2):=sum_le_sum (fun u _=>
      gaussian_projection_abs_tail hn (actual_normalized_vector_norm hd b u) hs)
    _=_:=by simp;ring

lemma sup_le_net {d k n:ℕ} [Fact (0 < d)] (hk:0 < k)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    {A:Finset (UnitSphere d)}
    (hA:∀ u:UnitSphere d,∃ v∈A,dist u.1 v.1 < 1/(2*polynomialGradConst k))
    {g:Space n} {s:ℝ} (hg:g∉badGaussian b A s):
    sphereSup (randomHarmonic b g) ≤ 2*s:=by
  let P:=randomHarmonic b g
  have hP:=randomHarmonic_harmonic b g
  let U:=sphereSup P
  have hU:0 ≤ U:=sphereSup_nonneg Fact.out hP.1.smooth.continuous
  have hB:∀ u:UnitSphere d,|P u.1| ≤ U:=(sphereSup_spec Fact.out hP.1.smooth.continuous).1
  obtain ⟨u,hu⟩:=(sphereSup_spec Fact.out hP.1.smooth.continuous).2
  obtain ⟨v,hv,hDist⟩:=hA u
  have hvB:|P v.1| ≤ s:=by
    by_contra! h
    exact hg (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,h⟩⟩)
  have hLap:=harmonic_unit_lipschitz hk hP.1 hU hB
    (x:=v.1) (y:=u.1) (by rw [sphere_unit_norm]) (by rw [sphere_unit_norm])
  have hD:‖u.1-v.1‖ ≤ 1/(2*polynomialGradConst k):=by rw [dist_eq_norm] at hDist; exact hDist.le
  have hL:|P u.1-P v.1| ≤ U/2:=hLap.trans (calc
    _ ≤ polynomialGradConst k*U*(1/(2*polynomialGradConst k)):=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (polynomialGradConst_pos k).le hU)
    _=_:=by field_simp [(polynomialGradConst_pos k).ne'];ring)
  have hT:|P u.1| ≤ |P u.1-P v.1|+|P v.1|:=by
    convert abs_add (P u.1-P v.1) (P v.1) using 1 <;> ring
  change U ≤ 2*s
  change |P u.1|=U at hu
  linarith

lemma gaussian_net_constant (L m:ℝ) (hL:1 < L) (hm:0 < m):
    ∃ C:ℝ,0 < C ∧ ∀ d:ℕ,0 < d→2*L^d*Real.exp (-(C*Real.sqrt (d:ℝ))^2/2) < m^2/16:=by
  let Q:=1+64/m^2
  have hQ:1 < Q:=lt_add_of_pos_right _ (by positivity)
  let C:=Real.sqrt (2*(Real.log L+Real.log Q))
  have hlogs:0 < Real.log L+Real.log Q:=add_pos (Real.log_pos hL) (Real.log_pos hQ)
  have hC:0 < C :=Real.sqrt_pos.mpr (by positivity)
  refine ⟨C,hC,?_⟩
  intro d hd
  have hdR:1≤(d:ℝ):=by exact_mod_cast hd
  have hLpow:L^d=Real.exp ((d:ℝ)*Real.log L):=by
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  have hCsq:C^2=2*(Real.log L+Real.log Q):=Real.sq_sqrt (by positivity)
  rw [hLpow,mul_assoc,←Real.exp_add,mul_pow,hCsq,Real.sq_sqrt (by positivity)]
  have hE:(d:ℝ)*Real.log L+ -(2*(Real.log L+Real.log Q)*(d:ℝ))/2=-(d:ℝ)*Real.log Q:=by ring
  rw [hE]
  have hE2:Real.exp (-(d:ℝ)*Real.log Q) ≤ 1/Q:=by
    have hE:Real.exp (-Real.log Q)=1/Q:=by rw [Real.exp_neg,Real.exp_log (show 0<Q by linarith),one_div]
    rw [←hE]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (Real.log_pos hQ).le]
  apply (mul_le_mul_of_nonneg_left hE2 (by norm_num:0≤(2:ℝ))).trans_lt
  have hQ0:0 < Q:=by linarith
  rw [show 2*(1/Q)=2/Q by ring,div_lt_iff₀ hQ0]
  have hId:Q*(m^2)=m^2+64:=by unfold Q;field_simp [hm.ne']
  rw [show m^2/16*Q=(m^2+64)/16 by rw [←hId];ring]
  nlinarith [sq_nonneg m]

/-- True Gaussian/net lower witness, with constants uniform in the
dimension for fixed positive degree. -/
theorem scalar_class_l1_lower (k:ℕ) (hk:0 < k):
    ∃ c:ℝ,0 < c ∧ ∀ d:ℕ,2 ≤ d→∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
      c/Real.sqrt (d:ℝ)≤∫ u:UnitSphere d,|P u.1| ∂sphereProb d:=by
  classical
  let D:=polynomialGradConst k
  let δ:=1/(2*D)
  have hδ:0<δ:=by unfold δ D;exact one_div_pos.mpr (mul_pos (by norm_num) (polynomialGradConst_pos k))
  let L:=1+2/δ
  have hL:1 < L:=lt_add_of_pos_right _ (by positivity)
  let m:=gaussianAbsMean
  have hm:0 < m :=gaussianAbsMean_pos
  obtain ⟨C,hC,hCtail⟩:=gaussian_net_constant L m hL hm
  refine ⟨m/(4*C),by positivity,?_⟩
  intro d hd
  have hd0:0 < d:=by omega
  letI:Fact (0 < d):=⟨hd0⟩
  let n:=Module.finrank ℝ (sphereHarmonicImage d k)
  let b:=sphereDegreeBasis d k
  letI:=gaussCoeff_probability n
  obtain ⟨A,hAc,hAnet⟩:=sphere_exists_net hd0 hδ
  let s:=C*Real.sqrt (d:ℝ)
  have hs:0 < s :=by unfold s;positivity
  have hBad:(gaussCoeff n).real (badGaussian b A s) < m^2/16:=by
    apply (badGaussian_measure hd b A hs).trans_lt
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAc (by norm_num:0≤(2:ℝ))) (Real.exp_pos _).le).trans_lt
      (hCtail d hd0)
  have hGood:m^2/16≤(gaussCoeff n).real (goodGaussian b):=goodGaussian_lower hd b
  have hNot:¬goodGaussian b⊆badGaussian b A s:=by
    intro he
    exact (not_lt_of_ge (hGood.trans (measureReal_mono he))) hBad
  rw [Set.not_subset] at hNot
  obtain ⟨g,hgGood,hgBad⟩:=hNot
  let Z:=randomHarmonic b g
  have hZ:=randomHarmonic_harmonic b g
  let U:=sphereSup Z
  have hU:0 ≤ U:=sphereSup_nonneg hd0 hZ.1.smooth.continuous
  have hUup:U ≤ 2*s:=sup_le_net hk b hAnet hgBad
  let X:=randomL1 b g
  have hX:m/2 ≤ X:=hgGood
  have hXU:X ≤ U:=by
    letI:=sphereProb_probability hd0
    have hI:=probability_sphere_integrable hd0 (hZ.1.smooth.continuous.comp continuous_subtype_val).abs
    have H:=integral_mono hI (integrable_const U) (sphereSup_spec hd0 hZ.1.smooth.continuous).1
    simpa [X,randomL1,Z,Measure.real,sphereProb_univ hd0] using H
  have hUpos:0 < U:=(half_pos hm).trans_le (hX.trans hXU)
  let P:=fun x=> U⁻¹*Z x
  refine ⟨P,sphereHarmonic_const_mul hZ _,?_,?_⟩
  · unfold P
    rw [sphereSup_scale hd0 hZ.1.smooth.continuous,abs_of_pos (inv_pos.mpr hUpos)]
    exact inv_mul_cancel₀ hUpos.ne'
  · have hInt:(∫ u:UnitSphere d,|P u.1| ∂sphereProb d)=X/U:=by
      simp only [P,abs_mul,abs_of_pos (inv_pos.mpr hUpos),integral_const_mul,X,randomL1,Z,div_eq_mul_inv]
      ring
    rw [hInt]
    have hS:0 < Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr (by positivity)
    calc
      _= (m/2)/(2*s):=by unfold s;field_simp [hS.ne',hC.ne',hm.ne'];ring
      _≤(m/2)/U:=div_le_div_of_nonneg_left (half_pos hm).le hUpos hUup
      _ ≤ X/U:=div_le_div_of_nonneg_right hX hUpos.le

theorem paper_proposition_4_1 (k:ℕ) (hk:0 < k):
    ∃ c C:ℝ,0 < c ∧ 0 < C ∧ ∀ d:ℕ,max 2 k ≤ d→
      (∀ P:Space d→ℝ,SphereHarmonic k P→sphereSup P=1→
        (∫ u:UnitSphere d,|P u.1| ∂sphereProb d) ≤ C/Real.sqrt (d:ℝ)) ∧
      ∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
        c/Real.sqrt (d:ℝ)≤∫ u:UnitSphere d,|P u.1| ∂sphereProb d:=by
  obtain ⟨c,hc,hLower⟩:=scalar_class_l1_lower k hk
  refine ⟨c,Real.sqrt 2*polynomialGradConst k,hc,mul_pos (Real.sqrt_pos.mpr (by norm_num)) (polynomialGradConst_pos k),?_⟩
  intro d hd
  have hd2:2 ≤ d:=(le_max_left _ _).trans hd
  refine ⟨?_,hLower d hd2⟩
  intro P hP hS
  simpa [hS] using scalar_class_l1_upper hd2 hk hP

end
end R356.Actual
