import PlanarFourier.OSTLongGeometry
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2300000

def localLongTop (mode:TreeMode)(T:TreeTop)(U:Dyadic):TreeTop:=
  let R:TreeTop:=⟨U,T.freq⟩
  ⟨U,match mode with
    | .lacunary=>T.freq-R.rad
    | .overlapLeft=>T.freq+R.rad
    | .overlapRight=>T.freq⟩

lemma localLongTop_rad (mode:TreeMode)(T:TreeTop)(U:Dyadic):
    (localLongTop mode T U).rad=1/(4*U.len):=rfl

lemma localLongTop_band (mode:TreeMode)(T:TreeTop)(U:Dyadic):
    (localLongTop mode T U).band=
      let R:=1/(4*U.len)
      match mode with
      | .lacunary=>Ico (T.freq-2*R) T.freq
      | .overlapLeft=>Ico T.freq (T.freq+2*R)
      | .overlapRight=>Ico (T.freq-R) (T.freq+R):=by
  cases mode <;> unfold localLongTop TreeTop.band TreeTop.rad TreeTop.len <;>dsimp <;>congr 1 <;>ring

lemma localLongTop_member {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}{U:Dyadic}
    (mode:TreeMode)(hP:treeMember P T)(hm:modeContains mode P T)(hsub:P.time.cell⊆U.cell):
    treeMember P (localLongTop mode T U):=by
  refine ⟨hsub,?_⟩
  have hM1:(1:ℝ)≤classM ρ:=by exact_mod_cast (classM_bounds ρ).1
  let R:=1/(4*U.len)
  have hR:0<R:=by unfold R;(have hpos0:=U.len_pos; positivity)
  have hsmall:2*R≤P.freq.len:=by
    unfold R
    rw [P.freq_len,show 2*(1/(4*U.len))=1/(2*U.len) from by ring]
    exact one_div_le_one_div_of_le (by (have hpos0:=P.time.len_pos; positivity))
      (by linarith [Dyadic.len_le_of_subset hsub])
  have hEq:=P.lowerCenter_eq
  have hmid:=hP.2 T.freq_mem_band
  change P.lowerCenter-P.freq.len≤T.freq∧T.freq<P.freq.center+P.freq.len at hmid
  rw [localLongTop_band]
  cases mode with
  | lacunary =>
      change Ico (T.freq-2*R) T.freq⊆P.middle
      have hL:=mode_lacunary_freq hP hm
      apply ico_subset_of_bounds <;>linarith [hL,hsmall,hmid.2]
  | overlapLeft =>
      change Ico T.freq (T.freq+2*R)⊆P.middle
      change lOverlaps P T∧T.freq≤P.lowerCell.lo at hm
      have hL:=mode_overlap_freq hm.1
      rw [lower_lo_eq] at hm
      apply ico_subset_of_bounds
      · exact hL.1
      · nlinarith [hm.2,hsmall,hEq,mul_nonneg (show 0≤(classM ρ:ℝ) by linarith) P.freq.len_pos.le]
  | overlapRight =>
      change Ico (T.freq-R) (T.freq+R)⊆P.middle
      change lOverlaps P T∧P.lowerCell.lo<T.freq at hm
      have hL:=mode_overlap_freq hm.1
      rw [lower_lo_eq] at hm
      apply ico_subset_of_bounds
      · linarith [hm.2,hsmall]
      · nlinarith [hL.2,hsmall,hEq,mul_nonneg (show 0≤(classM ρ:ℝ) by linarith) P.freq.len_pos.le]

lemma localLongTop_contains {ρ:TreeClass}{B:Finset (MultiTile ρ)}{T:TreeTop}{J U:Dyadic}
    (mode:TreeMode)(hT:∀P∈B,treeMember P T)(hm:∀P∈B,modeContains mode P T)
    (hU:U.len≤4*J.len):
    longLowerUnion B J⊆ (localLongTop mode T U).band:=by
  let R:=1/(4*U.len)
  have hR:0<R:=by unfold R;(have hpos0:=U.len_pos; positivity)
  have hRlow:6/(256*J.len)<R:=by
    have H:1/(16*J.len)≤R:=one_div_le_one_div_of_le (by (have hpos0:=U.len_pos; positivity))
      (by linarith [hU]:4*U.len≤16*J.len)
    have hh:6/(256*J.len)<1/(16*J.len):=by
      apply (div_lt_div_iff₀ (by (have hpos0:=J.len_pos; positivity)) (by (have hpos0:=J.len_pos; positivity))).mpr
      linarith [J.len_pos]
    exact hh.trans_le H
  intro u hu
  have H:=longLower_local mode hT hm u hu
  rw [localLongTop_band]
  cases mode <;> exact ⟨by linarith [H.1,hRlow,hR],by linarith [H.2,hRlow,hR]⟩

lemma localLongTop_admissible {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}{U:Dyadic}{M:ℤ}
    (mode:TreeMode)(hP:P.bounded M)(hT:T.admissible M)
    (hmem:treeMember P (localLongTop mode T U))(hU:U.cell⊆T.time.cell):
    (localLongTop mode T U).admissible M:=by
  let W:=localLongTop mode T U
  have hUb:U.bounded M:=by
    have hsub:=Dyadic.subset_bounds hU
    exact ⟨hT.1.1.trans hsub.1,hsub.2.trans hT.1.2⟩
  refine ⟨hUb,?_,?_⟩
  · have H:=tile_middle_bound hP (hmem.2 W.freq_mem_band)
    exact H.trans (by rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)];norm_num;linarith [show 0≤(2:ℝ)^M by positivity])
  · obtain ⟨a,ha⟩:=hT.2.2
    have hs:=Dyadic.bounded_scale hUb
    let d:ℕ:=(M+8-U.scale).toNat
    have hd:(d:ℤ)=M+8-U.scale:=Int.toNat_of_nonneg (by omega)
    have hrad:1/(4*U.len)=(2:ℝ)^d*TreeTop.freqStep M:=by
      rw [TreeTop.freqStep,←zpow_natCast,←zpow_add₀ (by norm_num:(2:ℝ)≠0),hd,
        show M+8-U.scale+(-M-10)= -U.scale-2 by ring,
        sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_neg,Dyadic.len]
      norm_num <;> ring
    cases mode with
    | lacunary =>
        refine ⟨a-(2^d:ℕ),?_⟩
        change T.freq-1/(4*U.len)=_
        rw [ha,hrad];push_cast;ring
    | overlapLeft =>
        refine ⟨a+(2^d:ℕ),?_⟩
        change T.freq+1/(4*U.len)=_
        rw [ha,hrad];push_cast;ring
    | overlapRight =>exact ⟨a,ha⟩

def longMarginal {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)(x:ℝ):ℝ≥0∞:=
  ∑i:Fin N,if ξ i.castSucc x∈longLowerUnion B J then ENNReal.ofReal (‖a i x‖^q) else 0

lemma longMarginal_measurable {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))(J:Dyadic)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)(hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    Measurable (longMarginal B J ξ a q):=by
  have hW:MeasurableSet (longLowerUnion B J):=by
    unfold longLowerUnion
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun P _=>P.lowerCell.cell_measurable)
  unfold longMarginal
  exact Finset.measurable_sum _ (fun i _=>Measurable.ite (hξ i.castSucc hW)
    (ENNReal.measurable_ofReal.comp (nonneg_rpow_measurable (ha i).norm (fun _=>norm_nonneg _) q)) measurable_const)

lemma longMarginal_mono_top {ρ:TreeClass}{N:ℕ}{B:Finset (MultiTile ρ)}{J:Dyadic}{W:TreeTop}
    (hW:longLowerUnion B J⊆W.band)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)(x:ℝ):
    longMarginal B J ξ a q x≤lowerMarginal W ξ a q x:=by
  unfold longMarginal lowerMarginal
  exact Finset.sum_le_sum (fun i _=>by
    by_cases H:ξ i.castSucc x∈longLowerUnion B J
    · simp [H,hW H]
    · simp [H])

/-- Actual (49), for the three literal tree modes separately, with
an actual nonempty admissible witness top and no density surrogate. -/
theorem actual_long_lower_density {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}{M:ℤ}
    (mode:TreeMode)(hB:B⊆fullTree S T)(hT:T.admissible M)
    (hm:∀P∈B,modeContains mode P T)(hJ:localGridCell B J)
    (hbounded:∀P∈S,P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q μ:ℝ}
    (hq:0<q)(hμ:0≤μ)(hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hD:cutoffDensityBound S M E ξ a q (μ^q)):
    (∫⁻x in E∩J.cell,longMarginal B J ξ a q x)≤
      ENNReal.ofReal (4*9^4*μ^q*J.len):=by
  by_cases hl:(longTiles B J).Nonempty
  · have hmem:∀P∈B,treeMember P T:=fun P hp=>(mem_fullTree.mp (hB hp)).2
    obtain ⟨P,hP,U,hPU,hUT,hUJ,hU4,hnear⟩:=localLong_witness_time hJ hmem hl
    let W:=localLongTop mode T U
    have hPW:treeMember P W:=localLongTop_member mode (hmem P hP) (hm P hP) hPU
    have hPS:P∈S:=(mem_fullTree.mp (hB hP)).1
    have hW:W.admissible M:=localLongTop_admissible mode (hbounded P hPS) hT hPW hUT
    have hWne:(fullTree S W).Nonempty:=⟨P,mem_fullTree.mpr ⟨hPS,hPW⟩⟩
    have hDensity:=hD W hW hWne
    have hsub:longLowerUnion B J⊆W.band:=localLongTop_contains mode hmem hm hU4
    have hp:∀x∈E∩J.cell,longMarginal B J ξ a q x≤
        ENNReal.ofReal (9^4)*(densityWeight W x*lowerMarginal W ξ a q x):=by
      intro x hx
      have hbase:1+|x-U.center|/U.len≤9:=by
        have H:|x-U.center|/U.len≤8:=(div_le_iff₀ U.len_pos).mpr (by linarith [hnear x hx.2])
        linarith
      have hweight:1≤ENNReal.ofReal (9^4)*densityWeight W x:=by
        unfold densityWeight
        change 1≤ENNReal.ofReal (9^4)*ENNReal.ofReal ((1+|x-U.center|/U.len)^(-4:ℝ))
        rw [←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hpos:0<1+|x-U.center|/U.len:=by have := U.len_pos; positivity
        rw [Real.rpow_neg hpos.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,
          ←div_eq_mul_inv,one_le_div₀ (pow_pos hpos 4)]
        exact pow_le_pow_left₀ hpos.le hbase 4
      refine (longMarginal_mono_top hsub ξ a q x).trans ?_
      rw [←mul_assoc]
      exact le_mul_of_one_le_left' hweight
    calc
      _≤∫⁻x in E∩J.cell,ENNReal.ofReal (9^4)*(densityWeight W x*lowerMarginal W ξ a q x):=
        lintegral_mono_ae ((ae_restrict_iff' (hE.inter J.cell_measurable)).mpr (Eventually.of_forall hp))
      _≤∫⁻x in E,ENNReal.ofReal (9^4)*(densityWeight W x*lowerMarginal W ξ a q x):=
        lintegral_mono_set inter_subset_left
      _=ENNReal.ofReal (9^4)*densityMass W E ξ a q:=by
        rw [lintegral_const_mul _ ((densityWeight_measurable W).mul (lowerMarginal_measurable W ξ a q hξ ha))]
        rfl
      _≤ENNReal.ofReal (9^4)*ENNReal.ofReal (μ^q*W.len):=mul_le_mul_left' hDensity _
      _≤_:=by
        rw [←ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        change 9^4*(μ^q*U.len)≤4*9^4*μ^q*J.len
        nlinarith [mul_nonneg (Real.rpow_nonneg hμ q) (sub_nonneg.mpr hU4)]
  · have he:longTiles B J=∅:=Finset.not_nonempty_iff_eq_empty.mp hl
    simp [longMarginal,longLowerUnion,he]

end
end PlanarFourier.OST
