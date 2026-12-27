import PlanarFourier.OSTDensityEnergyDefs
namespace PlanarFourier.OST
open Set MeasureTheory Filter Finset Real
open scoped ENNReal Classical BigOperators Topology
noncomputable section

def dilateMass {N:ℕ}(T:TreeTop)(ℓ:ℕ)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ):ℝ≥0∞:=
  ∫⁻ x in E∩T.time.dilate ((2:ℝ)^ℓ),lowerMarginal T ξ a q x

lemma exists_dilate_contains (T:TreeTop)(x:ℝ):∃ ℓ:ℕ,x∈T.time.dilate ((2:ℝ)^ℓ):=by
  have hT:=T.len_pos
  have hlim:Tendsto (fun ℓ:ℕ=>(2:ℝ)^ℓ*T.len/2) atTop atTop:=by
    simpa [div_eq_mul_inv,mul_assoc] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).atTop_mul_const
        (by positivity:0<T.len/2)
  obtain ⟨ℓ,hℓ⟩:∃ ℓ:ℕ,|x-T.time.center|<(2:ℝ)^ℓ*T.len/2:=
    (hlim.eventually_gt_atTop _).exists
  have h:=abs_lt.mp hℓ
  exact ⟨ℓ,by unfold Dyadic.dilate TreeTop.len at *;constructor <;> linarith [h.1,h.2]⟩

lemma densityWeight_shell (T:TreeTop)(x:ℝ):
    densityWeight T x≤∑' ℓ:ℕ,(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*
      (T.time.dilate ((2:ℝ)^ℓ)).indicator (fun _=>1) x:=by
  classical
  let ℓ:=Nat.find (exists_dilate_contains T x)
  have hℓ:=Nat.find_spec (exists_dilate_contains T x)
  refine le_trans ?_ (ENNReal.le_tsum ℓ)
  rw [indicator_of_mem hℓ,mul_one]
  by_cases hn:ℓ=0
  · rw [hn,pow_zero,mul_one]
    exact (densityWeight_le_one T x).trans (by norm_num)
  · have hprev : x∉T.time.dilate ((2:ℝ)^(ℓ-1)):=by
      intro hp
      exact (not_le_of_gt (show ℓ-1<ℓ by omega)) (Nat.find_min' _ hp)
    have habs:(2:ℝ)^(ℓ-1)*T.len/2≤|x-T.time.center|:=by
      by_contra! hh
      have H:=abs_lt.mp hh
      apply hprev
      change T.time.center-(2:ℝ)^(ℓ-1)*T.len/2≤x∧x<T.time.center+(2:ℝ)^(ℓ-1)*T.len/2
      constructor <;> linarith [H.1,H.2]
    have hpow : (2:ℝ)^ℓ/4≤1+|x-T.time.center|/T.len:=by
      have h: (2:ℝ)^(ℓ-1)/2≤|x-T.time.center|/T.len:=
        (le_div_iff₀ T.len_pos).2 (by linarith [habs])
      rw [show ℓ=(ℓ-1)+1 by omega,pow_succ]
      linarith
    have hreal : (1+|x-T.time.center|/T.len)^(-4:ℝ)≤
        (256:ℝ)*(1/16:ℝ)^ℓ:=by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hpow (by norm_num)).trans_eq ?_
      rw [Real.rpow_neg (by positivity),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,div_pow,
        inv_div,←pow_mul,pow_mul]
      norm_num
      rw [div_eq_mul_inv,←pow_mul,Nat.mul_comm ℓ 4,pow_mul,←inv_pow]
      norm_num
    unfold densityWeight
    have h:=ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,show ENNReal.ofReal (1/16:ℝ)=1/16 by norm_num [ENNReal.ofReal_div_of_pos]] at h

theorem densityMass_majorant {N:ℕ}(T:TreeTop)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q:ℝ)(hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i)):
    densityMass T E ξ a q≤∑' ℓ:ℕ,(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q := by
  let f:=lowerMarginal T ξ a q
  let W (ℓ:ℕ)(x:ℝ):ℝ≥0∞:=(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*
    (T.time.dilate ((2:ℝ)^ℓ)).indicator (fun _=>1) x*f x
  have hm (ℓ:ℕ):Measurable (W ℓ):=by
    unfold W
    exact (measurable_const.mul (measurable_const.indicator measurableSet_Ico)).mul
      (lowerMarginal_measurable T ξ a q hξ ha)
  unfold densityMass
  calc
    _≤∫⁻ x in E,∑' ℓ:ℕ,W ℓ x:=by
      apply lintegral_mono
      intro x
      refine (mul_le_mul_right' (densityWeight_shell T x) (f x)).trans_eq ?_
      simp_rw [W,ENNReal.tsum_mul_right]
    _=∑' ℓ:ℕ,∫⁻ x in E,W ℓ x:=lintegral_tsum (fun ℓ=>(hm ℓ).aemeasurable)
    _=_:=by
      apply tsum_congr
      intro ℓ
      unfold W dilateMass
      have haf : (fun x:ℝ=>(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*
          (T.time.dilate ((2:ℝ)^ℓ)).indicator (fun _=>1) x*f x)=
          fun x=>(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*
            ((T.time.dilate ((2:ℝ)^ℓ)).indicator (fun _=>1) x*f x):=by
        funext x; exact mul_assoc _ _ _
      rw [haf,lintegral_const_mul _ (by
        exact (measurable_const.indicator measurableSet_Ico).mul (lowerMarginal_measurable T ξ a q hξ ha))]
      have he:(fun x=>(T.time.dilate ((2:ℝ)^ℓ)).indicator (fun _=>1) x*f x)=
        (T.time.dilate ((2:ℝ)^ℓ)).indicator f:=by
        funext x;by_cases hh:x∈T.time.dilate ((2:ℝ)^ℓ) <;> simp [hh]
      rw [he,lintegral_indicator (show MeasurableSet (T.time.dilate ((2:ℝ)^ℓ)) from measurableSet_Ico),
        Measure.restrict_restrict (show MeasurableSet (T.time.dilate ((2:ℝ)^ℓ)) from measurableSet_Ico),inter_comm]

/-- The literal pigeonhole density inequality after decomposing the
true continuous weight. Valid for all real centers and scales. -/
theorem densityMass_pigeonhole {N:ℕ}(T:TreeTop)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(q d:ℝ)(hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i))
    (hd:0<d)(h:ENNReal.ofReal (d*T.len)<densityMass T E ξ a q):
    ∃ ℓ:ℕ,ENNReal.ofReal (d*T.len)<
      (512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q:=by
  by_contra! hn
  let C:=ENNReal.ofReal (d*T.len)
  have hC:C≠∞:=ENNReal.ofReal_ne_top
  have hterm (ℓ:ℕ) :
      (256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q≤
        C*(1/2:ℝ≥0∞)^(ℓ+1):=by
    have hfrac : (1/16:ℝ≥0∞)=(1/2)*(1/8):=by
      rw [one_div,one_div,one_div,←ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
      norm_num
    have hhalf : (1/2:ℝ≥0∞)*512=256:=by
      rw [one_div,show (512:ℝ≥0∞)=2*256 by norm_num,←mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]
    have he : ((256:ℝ≥0∞)*(1/16:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q)=
        (1/2:ℝ≥0∞)^(ℓ+1)*((512:ℝ≥0∞)*(1/8:ℝ≥0∞)^ℓ*dilateMass T ℓ E ξ a q):=by
      rw [hfrac,mul_pow,pow_succ,←hhalf]
      ac_rfl
    rw [he,mul_comm C]
    exact mul_le_mul_left' (hn ℓ) _
  have hh := (densityMass_majorant T E ξ a q hξ ha).trans (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one] at hh
  have hsum : (1/2:ℝ≥0∞)*(1-(1/2:ℝ≥0∞))⁻¹=1:=by
    rw [one_div,ENNReal.one_sub_inv_two,inv_inv,ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  rw [hsum,mul_one] at hh
  exact (not_le_of_gt h) hh

end
end PlanarFourier.OST
