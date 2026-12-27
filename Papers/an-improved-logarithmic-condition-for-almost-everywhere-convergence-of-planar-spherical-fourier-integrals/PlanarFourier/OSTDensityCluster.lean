import PlanarFourier.OSTDensityPigeonhole
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators
noncomputable section

lemma band_endpoint_of_overlap {T U:TreeTop}(h:U.rad≥T.rad)
    (hne:(U.band∩T.band).Nonempty):
    T.freq-T.rad∈U.band∨T.freq+T.rad∈U.band:=by
  obtain ⟨ξ,hU,hT⟩:=hne
  change U.freq-U.rad≤ξ∧ξ<U.freq+U.rad at hU
  change T.freq-T.rad≤ξ∧ξ<T.freq+T.rad at hT
  by_cases hleft : U.freq-U.rad≤T.freq-T.rad
  · exact Or.inl ⟨hleft,lt_of_le_of_lt hT.1 hU.2⟩
  · exact Or.inr ⟨hU.1.trans (le_of_lt hT.2),by
      push_neg at hleft
      linarith⟩

lemma clustered_time_subset {T U:TreeTop}(ℓ:ℕ)(hsize:U.len≤T.len)
    (hne:(enlargedPhase ℓ U∩enlargedPhase ℓ T).Nonempty):
    U.time.cell⊆T.time.dilate ((2:ℝ)^(ℓ+2)):=by
  obtain ⟨⟨y,ξ⟩,hU,hT⟩:=hne
  have hU' : U.time.center-(2:ℝ)^ℓ*U.len/2≤y∧y<U.time.center+(2:ℝ)^ℓ*U.len/2:=hU.1
  have hT' : T.time.center-(2:ℝ)^ℓ*T.len/2≤y∧y<T.time.center+(2:ℝ)^ℓ*T.len/2:=hT.1
  have hpow:1≤(2:ℝ)^ℓ:=one_le_pow₀ (by norm_num)
  have hsize':(2:ℝ)^ℓ*U.len≤(2:ℝ)^ℓ*T.len:=mul_le_mul_of_nonneg_left hsize (by positivity)
  have hlen:0<U.len:=U.len_pos
  have hlenT:0<T.len:=T.len_pos
  have he:=mul_le_mul_of_nonneg_right hpow hlenT.le
  intro z hz
  have hz' : U.time.center-U.len/2≤z∧z<U.time.center+U.len/2:=by
    change U.time.lo≤z∧z<U.time.hi at hz
    unfold TreeTop.len Dyadic.center
    rw [Dyadic.hi_eq_lo_add] at hz
    constructor <;> linarith [hz.1,hz.2]
  change T.time.center-(2:ℝ)^(ℓ+2)*T.len/2≤z∧z<T.time.center+(2:ℝ)^(ℓ+2)*T.len/2
  rw [pow_add]
  norm_num
  constructor <;> linarith [hU'.1,hU'.2,hT'.1,hT'.2,hz'.1,hz'.2,hsize,hsize',he]

lemma time_len_sum_for_endpoint (S:Finset TreeTop) (T:TreeTop)(ℓ:ℕ)(η:ℝ)
    (hD:(S:Set TreeTop).PairwiseDisjoint TreeTop.phase)
    (hη:∀ U∈S,η∈U.band)
    (hsub:∀ U∈S,U.time.cell⊆T.time.dilate ((2:ℝ)^(ℓ+2))):
    ∑ U∈S,U.len≤(2:ℝ)^(ℓ+2)*T.len:=by
  have hd:(S:Set TreeTop).PairwiseDisjoint (fun U=>U.time.cell):=by
    intro U hU V hV hne
    apply Set.disjoint_left.mpr
    intro x hxU hxV
    exact Set.disjoint_left.mp (hD hU hV hne) (show (x,η)∈U.phase from ⟨hxU,hη U hU⟩)
      (show (x,η)∈V.phase from ⟨hxV,hη V hV⟩)
  have hU : (⋃ U∈S,U.time.cell)⊆T.time.dilate ((2:ℝ)^(ℓ+2)):=by
    intro x hx
    obtain ⟨U,hS,hx⟩:=mem_iUnion₂.mp hx
    exact hsub U hS hx
  have hμ:=measure_mono (μ:=volume) hU
  rw [measure_biUnion_finset hd (fun _ _=>Dyadic.cell_measurable _)] at hμ
  simp_rw [Dyadic.cell_volume] at hμ
  rw [Dyadic.dilate,Real.volume_Ico,show T.time.center+(2:ℝ)^(ℓ+2)*T.time.len/2-
    (T.time.center-(2:ℝ)^(ℓ+2)*T.time.len/2)=(2:ℝ)^(ℓ+2)*T.len by unfold TreeTop.len;ring] at hμ
  rw [←ENNReal.ofReal_sum_of_nonneg (fun U _=>U.len_pos.le)] at hμ
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) T.len_pos.le)).mp hμ

/-- Cluster length estimate in the exact §4.4 secondary greedy
packing. The two endpoint families are handled separately. -/
theorem density_cluster_len (S:Finset TreeTop)(T:TreeTop)(ℓ:ℕ)
    (hD:(S:Set TreeTop).PairwiseDisjoint TreeTop.phase)
    (hSize:∀ U∈S,U.len≤T.len)
    (hInter:∀ U∈S,(enlargedPhase ℓ U∩enlargedPhase ℓ T).Nonempty):
    ∑ U∈S,U.len≤(2:ℝ)^(ℓ+3)*T.len:=by
  let A:=S.filter (fun U=>T.freq-T.rad∈U.band)
  let B:=S.filter (fun U=>T.freq+T.rad∈U.band)
  have hAB:A∪B=S:=by
    ext U
    simp only [Finset.mem_union,Finset.mem_filter,A,B]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
    · intro h
      have hR:=TreeTop.rad_mono (hSize U h)
      obtain ⟨⟨x,ξ⟩,hU,hT⟩:=hInter U h
      rcases band_endpoint_of_overlap hR ⟨ξ,hU.2,hT.2⟩ with hl|hr
      · exact Or.inl ⟨h,hl⟩
      · exact Or.inr ⟨h,hr⟩
  have hA:=time_len_sum_for_endpoint A T ℓ (T.freq-T.rad)
    (fun U hU V hV hne=>hD (mem_filter.mp hU).1 (mem_filter.mp hV).1 hne)
    (fun U hU=>(mem_filter.mp hU).2)
    (fun U hU=>clustered_time_subset ℓ (hSize U (mem_filter.mp hU).1) (hInter U (mem_filter.mp hU).1))
  have hB:=time_len_sum_for_endpoint B T ℓ (T.freq+T.rad)
    (fun U hU V hV hne=>hD (mem_filter.mp hU).1 (mem_filter.mp hV).1 hne)
    (fun U hU=>(mem_filter.mp hU).2)
    (fun U hU=>clustered_time_subset ℓ (hSize U (mem_filter.mp hU).1) (hInter U (mem_filter.mp hU).1))
  rw [←hAB]
  calc
    _≤(∑ U∈A,U.len)+(∑ U∈B,U.len):=by
      have he: (∑ U∈A∪B,U.len)+(∑ U∈A∩B,U.len)=(∑ U∈A,U.len)+(∑ U∈B,U.len):=Finset.sum_union_inter
      have hn:0≤∑ U∈A∩B,U.len:=Finset.sum_nonneg (fun U _=>U.len_pos.le)
      linarith
    _≤(2:ℝ)^(ℓ+2)*T.len+(2:ℝ)^(ℓ+2)*T.len:=add_le_add hA hB
    _=_:=by rw [show ℓ+3=(ℓ+2)+1 by omega,pow_succ];ring

end
end PlanarFourier.OST
