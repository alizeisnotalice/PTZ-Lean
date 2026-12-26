import R339.ActualSpreadMass
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def cellUnion {D:ℕ}(b N:ℕ)(T:Finset (Fin D→ℕ)):Set (Param D):=⋃u∈T,baseCell b N u
def positiveCells {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D)):Finset (Fin D→ℕ):=
    (baseFamily b n hn N).filter fun u=>0<digitLaw b n (baseCell b N u∩U)

lemma cellUnion_measurable {D:ℕ}(b N:ℕ)(T:Finset (Fin D→ℕ)):MeasurableSet (cellUnion b N T):=
    MeasurableSet.biUnion T.countable_toSet (fun u _=>baseCell_measurable b N u)

lemma actual_support_mass_inter {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(U:Set (Param D)):
    digitLaw b n (U∩digitSupport b n)=digitLaw b n U:=by
  haveI:=digitLaw_probability (D:=D) hb n hn
  have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
    rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,digitSupport_full hb n hn,tsub_self]
  exact measure_inter_conull hNull

lemma actual_positive_cells_mass {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D)):
    digitLaw b n U≤ (digitLaw b n (cellUnion b N (positiveCells b n hn N U))):=by
  let F:=baseFamily (D:=D) b n hn N
  let T:=positiveCells b n hn N U
  have hSupp:=baseFamily_cover (D:=D) (by omega:4≤b) n hn N
  have hSub:U∩digitSupport b n⊆⋃u∈F,(baseCell b N u∩U):=by
    intro x hx
    obtain ⟨u,hu⟩:=mem_iUnion.mp (hSupp hx.2)
    obtain ⟨hu1,hu2⟩:=mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu1,hu2,hx.1⟩⟩
  rw [←actual_support_mass_inter (by omega:4≤b) n hn U]
  refine (measure_mono hSub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have he:∑u∈F,digitLaw b n (baseCell b N u∩U)=∑u∈T,digitLaw b n (baseCell b N u∩U):=by
    symm
    apply Finset.sum_subset (show T⊆F from Finset.filter_subset _ _)
    intro u hu hnot
    have h:¬0<digitLaw b n (baseCell b N u∩U):=fun h=>hnot (Finset.mem_filter.mpr ⟨hu,h⟩)
    exact le_antisymm (le_of_not_gt h) (zero_le _)
  rw [he]
  unfold cellUnion
  rw [measure_biUnion_finset (fun u hu v hv hne=>baseCell_disjoint (by omega:4≤b) hne)
    (fun u _=>baseCell_measurable _ _ _)]
  exact Finset.sum_le_sum (fun u _=>measure_mono Set.inter_subset_left)

lemma actual_measure_subfamily_ratio {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)
    (T:Finset (Fin D→ℕ))(hT:T⊆baseFamily b n hn N):
    (digitLaw b n (cellUnion b N T)).toReal=(T.card:ℝ)/(baseFamily (D:=D) b n hn N).card:=by
  rw [cellUnion,baseFamily_measure hb n hn N hT,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,baseFamily_card hb n hn N]
  push_cast
  rw [inv_pow,div_eq_mul_inv]

/-- Actual relative-cardinality consequence after restricting to any
positive mass set. The subfamily need only have singular scales at
its own points. The exact equal cylinder masses give the ratio. -/
theorem actual_spread_subfamily {D B:ℕ}(hD:0<D)(hB:3≤B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    (N ℓ:ℕ)(U:Set (Param D))
    (hU:0<digitLaw (2^B) (fun a=>activeLevel B m (a+1)) U)
    (T:Finset (Fin D→ℕ))
    (hT:T⊆positiveCells (2^B) (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N U)
    (hSing:∀x∈cellUnion (2^B) N T,ℓ≤ (singularScales (cellUnion (2^B) N T) x (B*N)
      (spreadBeta D B (m (B*N)))).card):
    (T.card:ℝ)/(positiveCells (2^B) (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N U).card≤
      (spreadConst D B (m (B*N))/(digitLaw (2^B) (fun a=>activeLevel B m (a+1)) U).toReal)*
        (2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ)):=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let F:=baseFamily (D:=D) (2^B) n hn N
  let P:=positiveCells (2^B) n hn N U
  let μ:=digitLaw (D:=D) (2^B) n
  have hb:5≤2^B:=(show 5≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  haveI:IsProbabilityMeasure μ:=digitLaw_probability (by omega:4≤2^B) n hn
  have hUF:U=U:=rfl
  have hP:P⊆F:=Finset.filter_subset _ _
  have hT':T⊆F:=hT.trans hP
  have hMuP:=actual_positive_cells_mass hb n hn N U
  have H1:= (ENNReal.toReal_le_toReal (measure_ne_top μ U) (measure_ne_top μ _)).mpr hMuP
  change (μ U).toReal ≤ _ at H1
  rw [actual_measure_subfamily_ratio hb n hn N P hP] at H1
  have hMass:=actual_spread_mass hD hB m hm hmono N ℓ (cellUnion (2^B) N T)
    (cellUnion_measurable _ _ _) hSing
  have H2:= (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hMass
  rw [actual_measure_subfamily_ratio hb n hn N T hT',ENNReal.toReal_ofReal (by unfold spreadConst;positivity)] at H2
  have hμ:0<(μ U).toReal:=ENNReal.toReal_pos hU.ne' (measure_ne_top μ U)
  have hF:0<(F.card:ℝ):=by
    unfold F
    rw [baseFamily_card hb n hn N]
    positivity
  have hPc:0<(P.card:ℝ):=by
    by_contra! h
    have hp:(P.card:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    change (μ U).toReal≤ (P.card:ℝ)/(F.card:ℝ) at H1
    rw [hp,zero_div] at H1
    linarith
  change (T.card:ℝ)/(P.card:ℝ)≤ (spreadConst D B (m (B*N))/(μ U).toReal)*(2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ))
  change (μ U).toReal≤ (P.card:ℝ)/(F.card:ℝ) at H1
  change (T.card:ℝ)/(F.card:ℝ)≤ _ at H2
  have hPos:0≤ (T.card:ℝ)/(F.card:ℝ):=by positivity
  have hRatio:0<(P.card:ℝ)/(F.card:ℝ):=div_pos hPc hF
  calc
    (T.card:ℝ)/(P.card:ℝ)=((T.card:ℝ)/(F.card:ℝ))/((P.card:ℝ)/(F.card:ℝ)):=by field_simp [hF.ne',hPc.ne']
    _≤ ((T.card:ℝ)/(F.card:ℝ))/(μ U).toReal:=div_le_div_of_nonneg_left hPos hμ H1
    _≤ _ :=by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right H2 hμ.le

end
end R339.Actual
