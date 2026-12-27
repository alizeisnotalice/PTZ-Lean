import PlanarFourier.OSTEnergyPairFamilies
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped Classical ENNReal BigOperators
noncomputable section

def outsideWeight (I T:Dyadic):ℝ:=
  (∫⁻ x in T.cellᶜ,timeWeight I 8 x).toReal

lemma outsideWeight_nonneg (I T:Dyadic):0≤outsideWeight I T:=ENNReal.toReal_nonneg
lemma outsideWeight_le (I T:Dyadic):outsideWeight I T≤512:=by
  have hle:(∫⁻ x in T.cellᶜ,timeWeight I 8 x)≤∫⁻ x,timeWeight I 8 x:=by
    simpa only [Measure.restrict_univ] using lintegral_mono_set (f:=timeWeight I 8) (Set.subset_univ T.cellᶜ)
  have h: (∫⁻ x in T.cellᶜ,timeWeight I 8 x)≤512 := hle.trans (timeWeight8_integral I)
  unfold outsideWeight
  simpa using ENNReal.toReal_mono (by norm_num: (512:ℝ≥0∞)≠∞) h
lemma outsideWeight_finite (I T:Dyadic):(∫⁻ x in T.cellᶜ,timeWeight I 8 x)≠∞:=by
  have hle:(∫⁻ x in T.cellᶜ,timeWeight I 8 x)≤∫⁻ x,timeWeight I 8 x:=by
    simpa only [Measure.restrict_univ] using lintegral_mono_set (f:=timeWeight I 8) (Set.subset_univ T.cellᶜ)
  exact ne_top_of_le_ne_top (by norm_num) (hle.trans (timeWeight8_integral I))

lemma weightSum_disjoint_time {ρ:TreeClass}(A:Finset (MultiTile ρ))(I T:Dyadic)
    (hD:(A:Set (MultiTile ρ)).PairwiseDisjoint (fun Q=>Q.time.cell))
    (hL:∀ Q∈A,Q.time.len≤I.len)
    (hsub:∀ Q∈A,Q.time.cell⊆T.cellᶜ):
    ∑ Q∈A,Q.time.len*packetWeight 8 I.len I.center Q.time.center≤
      256*I.len*outsideWeight I T:=by
  have hpoint (Q:MultiTile ρ)(hQ:Q∈A):
    ENNReal.ofReal (Q.time.len*packetWeight 8 I.len I.center Q.time.center)≤
      ENNReal.ofReal (256*I.len)*(∫⁻ x in Q.time.cell,timeWeight I 8 x):=by
    have h : ∀ᵐ x ∂volume.restrict Q.time.cell,
        ENNReal.ofReal (packetWeight 8 I.len I.center Q.time.center)≤ENNReal.ofReal (256*I.len)*timeWeight I 8 x:=by
      filter_upwards [ae_restrict_mem Q.time.cell_measurable] with x hx
      have hh:=center_weight_le_local (hL Q hQ) 8 hx
      have he:packetWeight 8 I.len I.center Q.time.center=I.len*timeWeightReal I 8 Q.time.center:=
        packetWeight_as_normalized I 8 Q.time.center
      rw [he,timeWeight,←ENNReal.ofReal_mul (mul_nonneg (by norm_num) I.len_pos.le)]
      apply ENNReal.ofReal_le_ofReal
      have hh':timeWeightReal I 8 Q.time.center≤256*timeWeightReal I 8 x:=by
        simpa [timeWeightReal,show (2:ℝ)^8=256 by norm_num] using hh
      exact (mul_le_mul_of_nonneg_left hh' I.len_pos.le).trans_eq (by ring)
    have hh:=lintegral_mono_ae h
    rw [lintegral_const,Measure.restrict_apply_univ,Dyadic.cell_volume,
      ←ENNReal.ofReal_mul (packetWeight_nonneg _ I.len_pos _ _),lintegral_const_mul _ (timeWeight_measurable _ _)] at hh
    convert hh using 1 <;> rw [mul_comm]
  have hcover:(⋃ Q∈A,Q.time.cell)⊆T.cellᶜ:=by
    intro x hx
    obtain ⟨Q,hQ,hxQ⟩:=mem_iUnion₂.mp hx
    exact hsub Q hQ hxQ
  have hsum : (∑ Q∈A,ENNReal.ofReal (Q.time.len*packetWeight 8 I.len I.center Q.time.center))≤
      ENNReal.ofReal (256*I.len)*(∫⁻ x in T.cellᶜ,timeWeight I 8 x):=by
    calc
      _≤∑ Q∈A,ENNReal.ofReal (256*I.len)*(∫⁻ x in Q.time.cell,timeWeight I 8 x):=sum_le_sum hpoint
      _≤_:=by
        rw [←Finset.mul_sum,←lintegral_biUnion_finset hD (fun Q _=>Dyadic.cell_measurable Q.time)]
        exact mul_le_mul_left' (lintegral_mono_set hcover) _
  rw [←ENNReal.ofReal_sum_of_nonneg (fun Q _=>mul_nonneg Q.time.len_pos.le (packetWeight_nonneg _ I.len_pos _ _)),
    ←ENNReal.ofReal_toReal (outsideWeight_finite I T),←ENNReal.ofReal_mul (mul_nonneg (by norm_num) I.len_pos.le)] at hsum
  unfold outsideWeight
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) I.len_pos.le) (outsideWeight_nonneg I T))).mp hsum

/-- Cross-scale support partners of each actual selected packet are
summed in two disjoint time families, outside its selected top. -/
theorem actual_cross_partner_weight {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(hS:separated S)(h:EnergyForest S M c e B)
    {a:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B){P:MultiTile ρ}(hP:P∈a.core):
    ∑ Q∈smallOverlapPartners B P,Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center≤
      512*P.time.len*outsideWeight P.time a.top.time:=by
  let ξ₁:=P.freq.center-11/20*P.freq.len
  let ξ₂:=P.freq.center+11/20*P.freq.len
  let A:=smallEndpointPartners B P ξ₁
  let C:=smallEndpointPartners B P ξ₂
  have hA:=weightSum_disjoint_time A P.time a.top.time (smallEndpointPartners_disjoint hS h P ξ₁)
    (fun Q hQ=>(mem_filter.mp hQ).2.1.le) (fun Q hQ=>smallEndpointPartners_outside hS h ha hP ξ₁ hQ)
  have hC:=weightSum_disjoint_time C P.time a.top.time (smallEndpointPartners_disjoint hS h P ξ₂)
    (fun Q hQ=>(mem_filter.mp hQ).2.1.le) (fun Q hQ=>smallEndpointPartners_outside hS h ha hP ξ₂ hQ)
  have hnon (Q:MultiTile ρ):0≤Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center:=
    mul_nonneg Q.time.len_pos.le (packetWeight_nonneg _ P.time.len_pos _ _)
  calc
    _≤∑ Q∈A∪C,Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center:=
      sum_le_sum_of_subset_of_nonneg (smallOverlapPartners_cover B P) (fun Q _ _=>hnon Q)
    _≤(∑ Q∈A,Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center)+
        (∑ Q∈C,Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center):=by
      let f (Q:MultiTile ρ):ℝ:=Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center
      have he:(∑ Q∈A∪C,f Q)+(∑ Q∈A∩C,f Q)=(∑ Q∈A,f Q)+(∑ Q∈C,f Q):=Finset.sum_union_inter
      have hh:0≤∑ Q∈A∩C,f Q:=Finset.sum_nonneg (fun Q _=>hnon Q)
      change ∑ Q∈A∪C,f Q≤(∑ Q∈A,f Q)+(∑ Q∈C,f Q)
      linarith
    _≤_:=by linarith [hA,hC]

lemma outsideWeight_boundary (I T:Dyadic)(h:I.cell⊆T.cell):
    outsideWeight I T≤512*((1+(I.center-T.lo)/I.len)^(-4:ℝ)+(1+(T.hi-I.center)/I.len)^(-4:ℝ)):=by
  have h8:=timeWeight_outside_top h
  unfold outsideWeight
  have hfin : (512:ℝ≥0∞)*(ENNReal.ofReal ((1+(I.center-T.lo)/I.len)^(-4:ℝ))+
       ENNReal.ofReal ((1+(T.hi-I.center)/I.len)^(-4:ℝ)))≠∞:=by finiteness
  have hbound:=ENNReal.toReal_mono hfin h8
  have hL : 0≤1+(I.center-T.lo)/I.len:=add_nonneg zero_le_one (time_left_distance (I:=I) (T:=T) h)
  have hR : 0≤1+(T.hi-I.center)/I.len:=add_nonneg zero_le_one (time_right_distance (I:=I) (T:=T) h)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hL _),ENNReal.toReal_ofReal (Real.rpow_nonneg hR _)] at hbound
  exact hbound

/-- True local sum of the weight leaking outside a tree top,
summed through every occupied scale, with no dependence on the
number of scales. -/
theorem actual_tree_outside_sum {ρ:TreeClass}{S:Finset (MultiTile ρ)}
    (hS:separated S) (T:TreeTop)(A:Finset (MultiTile ρ))
    (hA:A⊆S)(hTree:∀ P∈A,treeMember P T∧lOverlaps P T):
    ∑ P∈A,P.time.len*outsideWeight P.time T.time≤
      (2048*pSeriesConst 4)*T.len:=by
  classical
  let K:=A.image (fun P=>P.time.scale)
  let Aₖ (k:ℤ):=A.filter (fun P=>P.time.scale=k)
  have hk (k:ℤ)(hK:k∈K):k≤T.time.scale:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hK
    exact Dyadic.scale_le_of_subset (hTree P hP).1.1
  have hscale (k:ℤ):
      ∑ P∈Aₖ k,P.time.len*outsideWeight P.time T.time≤
        (2:ℝ)^k*(1024*pSeriesConst 4):=by
    let U:=(Aₖ k).image MultiTile.time
    have hInj:Set.InjOn MultiTile.time (Aₖ k:Set (MultiTile ρ)):=by
      intro P hP Q hQ hEq
      exact same_time_lOverlaps_eq hS (hA (mem_filter.mp hP).1) (hA (mem_filter.mp hQ).1) hEq
        (hTree P (mem_filter.mp hP).1).2 (hTree Q (mem_filter.mp hQ).1).2
    have hU (I:Dyadic)(hI:I∈U):I.scale=k∧I.cell⊆T.time.cell:=by
      obtain ⟨P,hP,rfl⟩:=mem_image.mp hI
      exact ⟨(mem_filter.mp hP).2,(hTree P (mem_filter.mp hP).1).1.1⟩
    have hsum:=one_scale_boundary_sum U T.time k (fun I hI=>(hU I hI).1) (fun I hI=>(hU I hI).2)
    calc
      _=∑ I∈U,I.len*outsideWeight I T.time:=(sum_image (f:=fun I=>I.len*outsideWeight I T.time) hInj).symm
      _=(2:ℝ)^k*(∑ I∈U,outsideWeight I T.time):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro I hI
        rw [Dyadic.len,(hU I hI).1]
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _≤∑ I∈U,512*((1+(I.center-T.time.lo)/I.len)^(-4:ℝ)+(1+(T.time.hi-I.center)/I.len)^(-4:ℝ)):=
            sum_le_sum (fun I hI=>outsideWeight_boundary I T.time (hU I hI).2)
          _≤_:=by rw [←mul_sum];nlinarith
  calc
    _=∑ k∈K,∑ P∈Aₖ k,P.time.len*outsideWeight P.time T.time:=by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun P hP=>mem_image.mpr ⟨P,hP,rfl⟩) _
    _≤∑ k∈K,(2:ℝ)^k*(1024*pSeriesConst 4):=sum_le_sum (fun k _=>hscale k)
    _≤_:=by
      rw [←Finset.sum_mul]
      have hh:=mul_le_mul_of_nonneg_right (scale_sum_geometric K _ hk) (show 0≤(1024:ℝ)*pSeriesConst 4 from mul_nonneg (by norm_num) (pSeriesConst_nonneg 4))
      convert hh using 1 <;> unfold TreeTop.len Dyadic.len <;> ring

end
end PlanarFourier.OST
