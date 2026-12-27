import PlanarFourier.OSTGoodCancellationSchur
import PlanarFourier.OSTRestrictedInput
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex Metric
open scoped Classical ENNReal BigOperators
noncomputable section

lemma good_cell_shell_mass {F:Set ℝ}{lam:ℝ}{I:Dyadic}(hlam:0<lam)
    (hI:¬I.cell⊆fullMaxBad F lam)(j:ℕ):
    volume (F∩I.dilate ((2:ℝ)^j))≤ENNReal.ofReal (lam*(2:ℝ)^j*I.len):=by
  obtain ⟨x,hx,hgood⟩:=not_subset.mp hI
  let a:=I.center-(2:ℝ)^j*I.len/2
  let b:=I.center+(2:ℝ)^j*I.len/2
  have hab:a<b:=by
    unfold a b
    linarith [mul_pos (pow_pos (by norm_num:(0:ℝ)<2) j) I.len_pos]
  have hx':x∈Icc a b:=by
    have h:=cell_center_dist I hx
    have hp:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
    have hh:=mul_le_mul_of_nonneg_right hp I.len_pos.le
    have h' := abs_le.mp h
    unfold a b
    constructor<;>linarith [h'.1,h'.2]
  refine (measure_mono (inter_subset_inter_right _ (show I.dilate ((2:ℝ)^j)⊆Icc a b from
    fun y hy=>⟨hy.1,hy.2.le⟩))).trans ((good_interval_bound hlam hab hx' hgood).trans_eq ?_)
  congr 1
  unfold a b
  ring

theorem good_cell_weighted_mass {F:Set ℝ}{lam:ℝ}{I:Dyadic}(hlam:0<lam)
    (hI:¬I.cell⊆fullMaxBad F lam):
    (∫⁻ x in F,timeWeight I 4 x)≤ENNReal.ofReal (512*lam):=
  normalized_weight4_from_mass I F lam hlam.le (good_cell_shell_mass hlam hI)

lemma outside_three_distance {I J:Dyadic}(hJI:J.cell⊆I.cell){x:ℝ}(hx:x∉I.dilate 3):
    I.len≤|x-J.center|:=by
  have hc:=cell_center_dist I (hJI (center_mem_cell J))
  change ¬(I.center-3*I.len/2≤x∧x<I.center+3*I.len/2) at hx
  by_contra! hh
  have hdist:=abs_add (x-J.center) (J.center-I.center)
  rw [show x-J.center+(J.center-I.center)=x-I.center by ring] at hdist
  have h:|x-I.center|<3*I.len/2:=by linarith
  have h' := abs_lt.mp h
  exact hx ⟨by linarith [h'.1],by linarith [h'.2]⟩

lemma packet_tail_far {I J:Dyadic}(hJI:J.cell⊆I.cell){x:ℝ}(hx:x∉I.dilate 3):
    packetWeight 8 J.len J.center x≤(J.len/I.len)^4*packetWeight 4 J.len J.center x:=by
  let a:=1+|x-J.center|/J.len
  have ha:0<a:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) J.len_pos.le)
  have hJ:=J.len_pos
  have hI:=I.len_pos
  have hbase:I.len/J.len≤a:=by
    have h := (div_le_div_iff_of_pos_right hJ).2 (outside_three_distance hJI hx)
    unfold a
    linarith
  have hd:0<I.len/J.len:=div_pos hI hJ
  have hpow: (I.len/J.len)^4≤a^4:=pow_le_pow_left₀ hd.le hbase _
  have hinv:=inv_anti₀ (pow_pos hd 4) hpow
  have he:((I.len/J.len)^4)⁻¹=(J.len/I.len)^4:=by rw [←inv_pow,inv_div]
  rw [he] at hinv
  unfold packetWeight
  change (a^8)⁻¹≤(J.len/I.len)^4*(a^4)⁻¹
  have hsplit:(a^8)⁻¹=(a^4)⁻¹*(a^4)⁻¹:=by
    field_simp [ha.ne']
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

def farCoefficient {ρ:TreeClass}(P:MultiTile ρ)(I:Dyadic)(f:TimeL2):ℂ:=
  ∫ x in (I.dilate 3)ᶜ,star (tilePhysical P x)*f x

/-- Actual far coefficient using the full (not dyadic-only) good
point estimate, true physical decay, and true outside-3I distance. -/
theorem actual_good_far_coefficient:
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀P:MultiTile ρ,∀I:Dyadic,
      P.time.cell⊆I.cell→∀F:Set ℝ,MeasurableSet F→∀lam>0,
      (¬P.time.cell⊆fullMaxBad F lam)→∀f:TimeL2,restrictedInput f F→
      ‖farCoefficient P I f‖≤C*lam*Real.sqrt P.time.len*(P.time.len/I.len)^4:=by
  obtain ⟨K,hK,HK⟩:=uniform_modelPacket_decay 8
  refine ⟨512*K,by positivity,fun ρ P I hSub F hF lam hlam hGood f hf=>?_⟩
  let L:=P.time.len
  let d:=L/I.len
  let C:=K*Real.sqrt L*d^4
  have hP:=P.time.len_pos
  have hI:=I.len_pos
  have hD:0<d:=div_pos hP hI
  have hC:0≤C:=mul_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _)) (pow_nonneg hD.le _)
  have hm:MeasurableSet (I.dilate 3)ᶜ:=measurableSet_Ico.compl
  have hpoint:∀ᵐ x∂volume.restrict (I.dilate 3)ᶜ,
      ENNReal.ofReal ‖star (tilePhysical P x)*f x‖≤
        F.indicator (fun x=>ENNReal.ofReal C*timeWeight P.time 4 x) x:=by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hf] with x hx hfx
    by_cases hFx:x∈F
    · rw [indicator_of_mem hFx] at hfx ⊢
      rw [norm_mul,norm_star]
      rw [timeWeight,←ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left hfx (norm_nonneg _)).trans ?_
      rw [mul_one]
      have h:=HK ρ P x
      have he:K/(Real.sqrt L*(1+|x-P.time.center|/L)^8)=
        K/Real.sqrt L*packetWeight 8 L P.time.center x:=by
          simp only [packetWeight,div_eq_mul_inv,mul_inv_rev]
          ring
      change ‖tilePhysical P x‖≤K/(Real.sqrt L*(1+|x-P.time.center|/L)^8) at h
      rw [he] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (packet_tail_far hSub hx) (div_nonneg hK.le (Real.sqrt_nonneg _))).trans_eq ?_)
      unfold C d L
      rw [packetWeight_as_normalized]
      have hSL:P.time.len/Real.sqrt P.time.len=Real.sqrt P.time.len:=
        (div_eq_iff (Real.sqrt_pos.mpr hP).ne').2 (by rw [←pow_two,Real.sq_sqrt hP.le])
      calc
        _=K*(P.time.len/Real.sqrt P.time.len)*(P.time.len/I.len)^4*timeWeightReal P.time 4 x:=by ring
        _=_:=by rw [hSL]
    · rw [indicator_of_not_mem hFx] at hfx ⊢
      simp [le_antisymm hfx (norm_nonneg _)]
  have hLin:(∫⁻ x in (I.dilate 3)ᶜ,ENNReal.ofReal ‖star (tilePhysical P x)*f x‖)
       ≤ENNReal.ofReal (512*K*lam*Real.sqrt L*d^4):=by
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_indicator hF,Measure.restrict_restrict hF,lintegral_const_mul _ (timeWeight_measurable _ _)]
    have h:= (lintegral_mono_set (inter_subset_left: F∩(I.dilate 3)ᶜ⊆F)).trans (good_cell_weighted_mass hlam hGood)
    refine (mul_le_mul_left' h _).trans_eq ?_
    rw [←ENNReal.ofReal_mul hC]
    congr 1;unfold C;ring
  unfold farCoefficient
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←ofReal_integral_eq_lintegral_ofReal (coeff_integrable P f).integrableOn.norm (ae_of_all _ (fun _=>norm_nonneg _))] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le) hlam.le) (Real.sqrt_nonneg _)) (pow_nonneg hD.le _))).mp hLin

/-- Exact same-scale total time length inside the top for actual
overlapping-tree packets. Frequency duplicates cannot occur. -/
lemma same_scale_tree_time_length {ρ:TreeClass}{S A:Finset (MultiTile ρ)}(hS:separated S)
    (hA:A⊆S)(T:TreeTop)(hO:∀ P∈A,lOverlaps P T)
    (hSub:∀ P∈A,P.time.cell⊆T.time.cell)(k:ℤ)(hK:∀ P∈A,P.time.scale=k):
    ∑ P∈A,P.time.len≤T.len:=by
  have hD:(A:Set (MultiTile ρ)).PairwiseDisjoint (fun P=>P.time.cell):=by
    intro P hP Q hQ hne
    have hn:P.time≠Q.time:=fun ht=>hne (same_time_lOverlaps_eq hS (hA hP) (hA hQ) ht (hO P hP) (hO Q hQ))
    exact Dyadic.same_scale_disjoint ((hK P hP).trans (hK Q hQ).symm) hn
  have hU:(⋃ P∈A,P.time.cell)⊆T.time.cell:=by
    intro x hx
    obtain ⟨P,hP,hx⟩:=mem_iUnion₂.mp hx
    exact hSub P hP hx
  have h:=measure_mono (μ:=volume) hU
  rw [measure_biUnion_finset hD (fun P _=>P.time.cell_measurable)] at h
  simp_rw [Dyadic.cell_volume] at h
  rw [←ENNReal.ofReal_sum_of_nonneg (fun P _=>P.time.len_pos.le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff T.len_pos.le).mp h

theorem actual_good_far_energy:
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S A:Finset (MultiTile ρ),separated S→A⊆S→
      ∀ T:TreeTop,(∀ P∈A,lOverlaps P T)→(∀ P∈A,P.time.cell⊆T.time.cell)→
      ∀ F:Set ℝ,MeasurableSet F→∀lam>0,(∀P∈A,¬P.time.cell⊆fullMaxBad F lam)→
      ∀ f:TimeL2,restrictedInput f F→
      ∑ P∈A,‖farCoefficient P T.time f‖^2≤C*lam^2*T.len:=by
  obtain ⟨K,hK,HK⟩:=actual_good_far_coefficient
  refine ⟨2*K^2,by positivity,
    fun ρ S A hS hA T hO hSub F hF lam hlam hGood f hf=>?_⟩
  let V (k:ℤ):Finset (MultiTile ρ):=A.filter (fun P=>P.time.scale=k)
  let Kset:=A.image (fun P=>P.time.scale)
  have hk (k:ℤ)(hk:k∈Kset):k≤T.time.scale:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hk
    exact Dyadic.scale_le_of_subset (hSub P hP)
  have hsum:∑ P∈A,P.time.len*(P.time.len/T.len)^8≤2*T.len:=by
    calc
      _=∑ k∈Kset,∑ P∈V k,P.time.len*(P.time.len/T.len)^8:=by
        symm;unfold Kset V;exact sum_fiberwise_of_maps_to (fun P hP=>mem_image_of_mem _ hP) _
      _≤∑ k∈Kset,T.len*((2:ℝ)^k/T.len):=by
        apply sum_le_sum
        intro k hk'
        have hRow:=same_scale_tree_time_length hS (fun P hP=>hA (mem_filter.mp hP).1) T
          (fun P hP=>hO P (mem_filter.mp hP).1)
          (fun P hP=>hSub P (mem_filter.mp hP).1) k (fun P hP=>(mem_filter.mp hP).2)
        have hpow:((2:ℝ)^k/T.len)^8≤(2:ℝ)^k/T.len:=by
          have hh: (2:ℝ)^k/T.len≤1:=(div_le_one T.len_pos).2 ((zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).2 (hk k hk'))
          rw [←Real.rpow_natCast]
          exact Real.rpow_le_self_of_le_one (div_nonneg (by positivity) T.len_pos.le) hh (by norm_num)
        calc
          _=(∑ P∈V k,P.time.len)*((2:ℝ)^k/T.len)^8:=by
            rw [Finset.sum_mul]
            apply sum_congr rfl
            intro P hP
            have he:P.time.len=(2:ℝ)^k:=by unfold Dyadic.len;rw [(mem_filter.mp hP).2]
            rw [he]
          _≤_:=mul_le_mul hRow hpow (by positivity) T.len_pos.le
      _≤_:=by
        have h:=scale_sum_geometric Kset T.time.scale hk
        convert h using 1
        · apply sum_congr rfl
          intro k hk
          field_simp [T.len_pos.ne']
  calc
    _≤∑ P∈A,(K*lam*Real.sqrt P.time.len*(P.time.len/T.len)^4)^2:=by
      apply sum_le_sum
      intro P hP
      exact pow_le_pow_left₀ (norm_nonneg _) (HK ρ P T.time (hSub P hP) F hF lam hlam (hGood P hP) f hf) _
    _=K^2*lam^2*(∑ P∈A,P.time.len*(P.time.len/T.len)^8):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro P hP
      simp_rw [mul_pow,Real.sq_sqrt P.time.len_pos.le,←pow_mul]
      ring
    _≤_:= (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end
end PlanarFourier.OST
