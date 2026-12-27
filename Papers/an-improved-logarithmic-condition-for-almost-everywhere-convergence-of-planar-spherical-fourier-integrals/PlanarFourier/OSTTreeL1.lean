import PlanarFourier.OSTOverlapLocalL1
import PlanarFourier.OSTLongGridBasic
import PlanarFourier.OSTLacunaryGlobal

/- Canonical consolidated source component: PlanarFourier.OSTLongGridIntegrals -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators SchwartzMap
open Function
noncomputable section
set_option maxHeartbeats 2300000

lemma overlap_interval_Cauchy (V:ℝ→ℝ)(hV:Measurable V)(T:TreeTop):
    (∫⁻y in T.time.dilate 11,ENNReal.ofReal (V y))≤
      (∫⁻y,ENNReal.ofReal (V y^2))^(1/(2:ℝ))*ENNReal.ofReal (Real.sqrt (11*T.len)):=by
  have h22:((2:ℝ).HolderConjugate 2):=by norm_num [Real.holderConjugate_iff]
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (T.time.dilate 11)) h22
    (f:=fun y=>ENNReal.ofReal (V y)) (g:=fun _=>1)
    (ENNReal.measurable_ofReal.comp hV).aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  have hvol:volume (T.time.dilate 11)=ENNReal.ofReal (11*T.len):=by rw [Dyadic.dilate,Real.volume_Ico];congr 1;change _=11*T.time.len;ring
  rw [hvol,ENNReal.ofReal_rpow_of_nonneg (by (have hpos0:=T.len_pos; positivity)) (by norm_num:0≤1/(2:ℝ)),
      ←Real.sqrt_eq_rpow] at H
  -- The L² application below always uses nonnegative V, but this
  -- comparison only needs max (V,0)^2≤V².
  have hpower:∀y:ℝ,(ENNReal.ofReal (V y))^(2:ℝ)≤ENNReal.ofReal (V y^2):=by
    intro y
    by_cases hv:0≤V y
    · rw [ENNReal.ofReal_rpow_of_nonneg hv (by norm_num),Real.rpow_two]
    · rw [ENNReal.ofReal_eq_zero.2 (le_of_not_ge hv),ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le _
  have hset:(∫⁻y in T.time.dilate 11,ENNReal.ofReal (V y^2))≤
      ∫⁻y in (Set.univ:Set ℝ),ENNReal.ofReal (V y^2):=
    lintegral_mono_set (subset_univ _)
  have hEn:(∫⁻y in T.time.dilate 11,(ENNReal.ofReal (V y))^(2:ℝ))≤
      ∫⁻y,ENNReal.ofReal (V y^2):=by
    simpa only [Measure.restrict_univ] using (lintegral_mono hpower).trans hset
  exact H.trans (mul_le_mul_right' (ENNReal.rpow_le_rpow hEn (by norm_num)) _)

/-- Turn a uniform-in-x local estimate valid for almost every
basepoint y of J into a genuine integral over J, with no selection
of an arbitrary maximizing point. -/
lemma integrate_local_constant (J:Dyadic)(K:ℝ≥0∞)(H:ℝ→ℝ≥0∞)
    (hHm:Measurable H)(L:ℝ≥0∞)
    (h:∀ᵐ y ∂(volume.restrict J.cell),L≤K*ENNReal.ofReal J.len*H y):
    L≤K*∫⁻y in J.cell,H y:=by
  have hInt:=lintegral_mono_ae h
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,J.cell_volume,
    lintegral_const_mul _ hHm] at hInt
  have hL:ENNReal.ofReal J.len≠0:=(ENNReal.ofReal_pos.mpr J.len_pos).ne' 
  have hLt:ENNReal.ofReal J.len≠∞:=ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_right hL hLt).mp (by calc
    L*ENNReal.ofReal J.len≤K*ENNReal.ofReal J.len*∫⁻y in J.cell,H y:=hInt
    _=(K*∫⁻y in J.cell,H y)*ENNReal.ofReal J.len:=by ac_rfl)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTOverlapLongGlobal -/

namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators SchwartzMap
open Filter
noncomputable section
set_option maxHeartbeats 2800000

lemma overlapLocal_average_bound (A:ℝ)(hA:0<A)
    (hkernel:∀ (L:ℝ)(hL:0<L)(x:ℝ),‖realInverseSchwartz (lowpassDilate L hL) x‖≤A/L/(1+|x|/L)^2)
    {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{M:ℤ}
    (mode:TreeMode)(hsep:separated S)(hB:B⊆fullTree S T)(hT:T.admissible M)
    (hmode:∀P∈B,modeContains mode P T)(ho:∀P∈B,lOverlaps P T)
    {j:ℤ}(hj:-1≤j∧j≤1)(hJoff:∀P∈B,freqOffset P T=j)
    {p q:ℤ}(hpq:p≤q)(hBounds:∀P∈B,p≤P.time.scale∧P.time.scale≤q)
    (hbounded:∀P∈S,P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{s r μ:ℝ}
    (hsr:s.HolderConjugate r)(hr:2<r)(hμ:0≤μ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))(hm:∀x,StrictMono (fun i=>ξ i x))
    (hD:cutoffDensityBound S M E ξ a s (μ^s))(c:MultiTile ρ→ℂ)(J:{J:Dyadic//localGridCell B J}):
    (∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)≤
      ENNReal.ofReal (32*A*4*9^4*μ)*
      ∫⁻y in J.1.cell,ENNReal.ofReal (realHL (treeCutoffV B T c p q r) y):=by
  let V:=treeCutoffV B T c p q r
  let D:=fun x=>longMarginal B J.1 ξ a s x
  let H:=fun y=>ENNReal.ofReal (realHL V y)
  let C:=32*A*4*9^4*μ
  have hJlen:0<J.1.len:=J.1.len_pos
  let L:=∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖
  have hC:0≤C:=by unfold C;positivity
  have hV0:∀y,0≤V y:=fun y=>cutoffVariationReal_nonneg ..
  have hVm:Measurable V:=cutoffVariationReal_measurable ..
  have hVI:Integrable V volume:=cutoffVariationReal_integrable hr ..
  have hDm:Measurable D:=longMarginal_measurable B J.1 ξ a s hξ ha
  have hD':=(actual_long_lower_density mode hB hT hmode J.2 hbounded hE hsr.pos hμ hξ ha hD)
  have hHolder:=marginal_root_holder hsr hμ B J.1 E ξ a hξ ha hD'
  have hrel:∀ᵐ y ∂ (volume.restrict J.1.cell),L≤ENNReal.ofReal C*ENNReal.ofReal J.1.len*H y:=by
    filter_upwards [(lowpass_maximal_point A hA hkernel V hVm hVI hV0).filter_mono
      (ae_mono Measure.restrict_le_self),ae_restrict_mem J.1.cell_measurable] with y hy hyJ
    have hxrel:∀x∈E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖≤
      (ENNReal.ofReal (32*A)*H y)*D x^(1/s):=by
      intro x hx
      have hxy:|x-y|≤J.1.len:=by
        have hx':J.1.lo≤x∧x<J.1.hi:=hx.2
        have hy':J.1.lo≤y∧y<J.1.hi:=hyJ
        rw [J.1.hi_eq_lo_add] at hx' hy'
        exact abs_le.mpr ⟨by linarith [hx'.1,hy'.2],by linarith [hx'.2,hy'.1]⟩
      have hp:=overlap_long_dual_bound (J:=J.1) hsep hB ho hj hJoff hpq hBounds (hm x) a c hsr hr
      have hk:=hy J.1.len J.1.len_pos x hxy
      exact hp.trans ((mul_le_mul_left' hk _).trans_eq (by ac_rfl))
    calc
      L≤∫⁻x in E∩J.1.cell,(ENNReal.ofReal (32*A)*H y)*D x^(1/s):=
        lintegral_mono_ae ((ae_restrict_iff' (hE.inter J.1.cell_measurable)).mpr (Eventually.of_forall hxrel))
      _=(ENNReal.ofReal (32*A)*H y)*∫⁻x in E∩J.1.cell,D x^(1/s):=
        lintegral_const_mul _ (show Measurable (fun x=>longMarginal B J.1 ξ a s x^(1/s)) from ENNReal.continuous_rpow_const.measurable.comp hDm)
      _≤ (ENNReal.ofReal (32*A)*H y)*ENNReal.ofReal (4*9^4*μ*J.1.len):=mul_le_mul_left' hHolder _
      _=_:=by
        rw [mul_comm _ (ENNReal.ofReal (4*9^4*μ*J.1.len)),←mul_assoc,←ENNReal.ofReal_mul (by positivity),
          show (4*9^4*μ*J.1.len)*(32*A)=C*J.1.len by unfold C;ring,ENNReal.ofReal_mul hC]
  exact integrate_local_constant J.1 (ENNReal.ofReal C) H (ENNReal.measurable_ofReal.comp (realHL_measurable V)) L hrel

/-- The actual nonlacunary long contribution, for one fixed dyadic
offset, in the countable maximal interval partition. -/
theorem actual_overlap_long_tree_L1 (s r:ℝ)(hsr:s.HolderConjugate r)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S B:Finset (MultiTile ρ),∀T:TreeTop,∀M:ℤ,∀mode:TreeMode,
    separated S→B⊆fullTree S T→T.admissible M→
    (∀P∈B,modeContains mode P T)→ (∀P∈B,lOverlaps P T)→
    ∀j:ℤ,(-1≤j∧j≤1)→ (∀P∈B,freqOffset P T=j)→ (∀P∈S,P.bounded M)→
    ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    ∀μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a s (μ^s)→
    ∀c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
    (∑'J:{J:Dyadic//localGridCell B J},
      ∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)≤
      ENNReal.ofReal (C*e*μ*T.len):=by
  obtain ⟨A,hA,hkernel⟩:=lowpass_kernel_decay
  obtain ⟨C1,hC1,Hvar⟩:=actual_finite_cutoff_variation_L2 r hr
  obtain ⟨A4,hA4,H4⟩:=uniform_modelPacket_decay 4
  let C2:ℝ:=16*A4^2*(1+weightMass 4)^2
  let C3:ℝ:=24*C1*C2
  let C:ℝ:=32*A*4*9^4*Real.sqrt (11*C3)
  have hC2:0<C2:=by unfold C2;(have hw:=weightMass_nonneg 4; positivity)
  have hC3:0<C3:=by unfold C3;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro ρ S B T M mode hsep hB hT hmode ho j hj hoff hbounded N E hE ξ a hξ ha hm μ e hμ he hD c hCenergy
  have hTlen:0<T.len:=T.len_pos
  by_cases hne:B.Nonempty
  · let F:=tileTimeSet B
    let p:=F.min' (hne.image _)
    let q:=F.max' (hne.image _)
    have hpq:p≤q:=Finset.min'_le F _ (Finset.max'_mem _ _)
    have hBounds:∀P∈B,p≤P.time.scale∧P.time.scale≤q:=fun P hp=>⟨Finset.min'_le F _ (mem_image_of_mem _ hp),
      Finset.le_max' F _ (mem_image_of_mem _ hp)⟩
    let V:=treeCutoffV B T c p q r
    have hV0:∀y,0≤V y:=fun y=>cutoffVariationReal_nonneg ..
    have hVm:Measurable V:=cutoffVariationReal_measurable ..
    have hVI:Integrable V volume:=cutoffVariationReal_integrable hr ..
    let Eset:=B.image (fun P=>P.freq.scale)
    let b:=fun i=>demodBlock B T c i
    have hsepSpec:∀i∈Eset,∀j∈Eset,i≠j→∀u,b i u=0∨b j u=0:=by
      intro i hi j hj hne u
      by_contra! HH
      obtain ⟨P,hP,hPe⟩:=mem_image.mp hi
      obtain ⟨Q,hQ,hQe⟩:=mem_image.mp hj
      have hI:(scaleTiles B i).Nonempty:=⟨P,mem_filter.mpr ⟨hP,hPe⟩⟩
      have hJ:(scaleTiles B j).Nonempty:=⟨Q,mem_filter.mpr ⟨hQ,hQe⟩⟩
      exact Set.disjoint_left.mp (@block_orthogonal_spectrum ρ S B T hsep
        (fun P hP=>(mem_fullTree.mp (hB hP)).1) ho c i j hI hJ hne) (demodBlock_support ho c i HH.1) (demodBlock_support ho c j HH.2)
    have hV2:=Hvar Eset b (q+2) ((q+1-p).toNat) (fun i _=>demodBlock_compact B T c i)
      (fun i _=>demodBlock_low_support ho c i) (fun i _=>demodBlock_high_support ho c i) hsepSpec
    have hBlt:B⊆lTree S T:=fun P hP=>mem_lTree.mpr ⟨ (mem_fullTree.mp (hB hP)).1,
      (mem_fullTree.mp (hB hP)).2,ho P hP⟩
    have hsum:∑P∈B,‖c P‖^2≤e^2*T.len:=(sum_le_sum_of_subset_of_nonneg hBlt (fun _ _ _=>sq_nonneg _)).trans (hCenergy _ hT)
    have hE2:∑i∈Eset,lineEnergy (realInverseSchwartz (b i))≤ENNReal.ofReal (C2*e^2*T.len):=by
      simp_rw [lineEnergy_schwartz]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>schwartz_energy_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤∑i∈Eset,C2*∑P∈scaleTiles B i,‖c P‖^2:=by
          apply Finset.sum_le_sum
          intro i hi
          refine (actual_block_energy hsep hB c A4 hA4 H4 i).trans ?_
          have H:(weightMass 4)^2≤ (1+weightMass 4)^2:=by nlinarith [weightMass_nonneg 4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity))
            (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
        _≤_:=by rw [←Finset.mul_sum,scale_partition_energy];nlinarith [mul_le_mul_of_nonneg_left hsum hC2.le]
    have hHL:(∫⁻y,ENNReal.ofReal ((realHL V y)^2))≤ENNReal.ofReal (C3*e^2*T.len):=by
      refine (realHL_l2 V hVm hVI hV0).trans ?_
      refine (mul_le_mul_left' (hV2.trans (mul_le_mul_left' hE2 _)) _).trans_eq ?_
      rw [show (24:ℝ≥0∞)=ENNReal.ofReal 24 by norm_num,←mul_assoc,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
      congr 1;unfold C3;ring
    have hlocal:∀J:{J:Dyadic//localGridCell B J},
      (∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)≤
        ENNReal.ofReal (32*A*4*9^4*μ)*∫⁻y in J.1.cell,ENNReal.ofReal (realHL V y):=
      fun J=>overlapLocal_average_bound A hA hkernel mode hsep hB hT hmode ho hj hoff hpq hBounds hbounded hE hsr hr hμ hξ ha hm hD c J
    have hz:∀J:{J:Dyadic//localGridCell B J},¬ (longTiles B J.1).Nonempty→
       (∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)=0:=by
      intro J h
      simp [Finset.not_nonempty_iff_eq_empty.mp h,tileOutput]
    let Fgrid:=fun J:{J:Dyadic//localGridCell B J}=>
      ∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖
    change (∑'J,Fgrid J)≤_
    rw [longGrid_sum_restrict Fgrid hz]
    refine (ENNReal.tsum_le_tsum (fun J:ActiveLongGrid B=>hlocal J.1)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_left' (activeLongGrid_lintegral (fun P hP=>(mem_fullTree.mp (hB hP)).2)
      (fun y=>ENNReal.ofReal (realHL V y))) _).trans ?_
    have hCs:=overlap_interval_Cauchy (realHL V) (realHL_measurable V) T
    refine (mul_le_mul_left' (hCs.trans (mul_le_mul_right' (ENNReal.rpow_le_rpow hHL (by norm_num)) _)) _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),←Real.sqrt_eq_rpow,
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [←Real.sqrt_mul (by positivity),show C3*e^2*T.len*(11*T.len)=11*C3*(e*T.len)^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (mul_nonneg he T.len_pos.le)]
    unfold C;ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [longTiles,tileOutput]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTTreeL1 -/


namespace PlanarFourier.OST
open Set MeasureTheory Finset
open scoped Classical ENNReal BigOperators Function
open Function
noncomputable section
set_option maxHeartbeats 2700000

lemma actual_local_partition_bound {ρ:TreeClass}{B:Finset (MultiTile ρ)}
    {N:ℕ}(E:Set ℝ)(hE:MeasurableSet E)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    (∫⁻x in E,ENNReal.ofReal ‖tileOutput B ξ a c x‖)≤
      (∑'J:{J:Dyadic//localGridCell B J},∫⁻x in E∩J.1.cell,
        ENNReal.ofReal ‖tileOutput (shortTiles B J.1) ξ a c x‖)+
      (∑'J:{J:Dyadic//localGridCell B J},∫⁻x in E∩J.1.cell,
        ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖):=by
  by_cases hne:B.Nonempty
  · let U:=fun J:{J:Dyadic//localGridCell B J}=>E∩J.1.cell
    have hU:(⋃J,U J)=E:=by
      rw [←Set.inter_iUnion,localGrid_cover hne,inter_univ]
    have hm:∀J,MeasurableSet (U J):=fun J=>hE.inter J.1.cell_measurable
    have hd:Pairwise (Disjoint on U):=fun I J h=>Disjoint.mono inter_subset_right inter_subset_right (localGrid_pairwise h)
    conv_lhs => rw [←hU,lintegral_iUnion hm hd]
    refine (ENNReal.tsum_le_tsum (fun J=>?_ )).trans_eq ENNReal.tsum_add
    have hunion:shortTiles B J.1∪longTiles B J.1=B:=by
      ext P
      unfold shortTiles longTiles
      simp only [Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨hP,_⟩|⟨hP,_⟩) <;> exact hP
      · intro hP
        rcases le_or_gt P.time.scale (J.1.scale+7) with h|h
        · exact Or.inl ⟨hP,h⟩
        · exact Or.inr ⟨hP,h⟩
    have hd':Disjoint (shortTiles B J.1) (longTiles B J.1):=by
      apply Finset.disjoint_left.mpr
      intro P hs hl
      have hS:=(Finset.mem_filter.mp hs).2
      have hL:=(Finset.mem_filter.mp hl).2
      omega
    have hEq:∀x,tileOutput B ξ a c x=tileOutput (shortTiles B J.1) ξ a c x+tileOutput (longTiles B J.1) ξ a c x:=by
      intro x
      unfold tileOutput
      conv_lhs => rw [←hunion,Finset.sum_union hd']
    have hp:∀x,ENNReal.ofReal ‖tileOutput B ξ a c x‖≤
        ENNReal.ofReal ‖tileOutput (shortTiles B J.1) ξ a c x‖+
        ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖:=by
      intro x
      rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),hEq]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    refine (lintegral_mono hp).trans_eq ?_
    exact lintegral_add_left (ENNReal.measurable_ofReal.comp (tileOutput_measurable _ ξ a c hξ ha).norm) _
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne,tileOutput]

def modeTag {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):Fin 3:=
  if lOverlaps P T then if T.freq≤P.lowerCell.lo then 1 else 2 else 0
def offsetTag {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):Fin 3:=
  if freqOffset P T= -1 then 0 else if freqOffset P T=0 then 1 else 2
def tagMode (k:Fin 3):TreeMode:=if k=0 then .lacunary else if k=1 then .overlapLeft else .overlapRight
def treeTag {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):Fin 3×Fin 3:=(modeTag P T,offsetTag P T)

lemma modeTag_sound {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop):modeContains (tagMode (modeTag P T)) P T:=by
  by_cases h:lOverlaps P T
  · by_cases hf:T.freq≤P.lowerCell.lo
    · simp [modeTag,tagMode,modeContains,h,hf]
    · simp [modeTag,tagMode,modeContains,h,hf,lt_of_not_ge hf]
  · simp [modeTag,tagMode,modeContains,h]
lemma modeTag_overlap {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:modeTag P T≠0):lOverlaps P T:=by
  by_contra hn
  apply h
  simp [modeTag,hn]
lemma offsetTag_sound {ρ:TreeClass}{P:MultiTile ρ}{T:TreeTop}(h:lOverlaps P T):
    freqOffset P T=((offsetTag P T).val:ℤ)-1:=by
  have H:=freqOffset_small h
  unfold offsetTag
  rcases H with h|h|h <;>simp [h]

/-- The actual single-tree L¹ endpoint used by the p=2 variational
Carleson proof. Each literal sub-tree type has its actual local
partition and analytic estimate; no tree bound is a hypothesis. -/
theorem OST_tree_L1 (q r:ℝ)(hqr:q.HolderConjugate r)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S B:Finset (MultiTile ρ),∀T:TreeTop,∀M:ℤ,
    separated S→T.admissible M→ (∀P∈S,P.bounded M)→B⊆fullTree S T→
    ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    (∀x,∑i:Fin N,‖a i x‖^q≤1)→
    ∀ μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a q (μ^q)→
    ∀c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
    (∫⁻x in E,ENNReal.ofReal ‖tileOutput B ξ a c x‖)≤ENNReal.ofReal (C*e*μ*T.len):=by
  obtain ⟨C0,hC0,H0⟩:=actual_short_tree_L1 hqr
  obtain ⟨C1,hC1,H1⟩:=actual_lacunary_long_tree_L1 q r hqr
  obtain ⟨C2,hC2,H2⟩:=actual_overlap_long_tree_L1 q r hqr hr
  let K:=C0+C1+C2
  have hK:0<K:=by unfold K;positivity
  refine ⟨9*K,by positivity,?_⟩
  intro ρ S B T M hsep hT hbounded hB N E hE ξ a hξ ha hm hbudget μ e hμ he hD c hC
  have hTlen:0<T.len:=T.len_pos
  let G:=fun k:Fin 3×Fin 3=>B.filter (fun P=>treeTag P T=k)
  have hG:∀k,G k⊆fullTree S T:=fun k P hp=>hB (mem_filter.mp hp).1
  have hEst:∀k:Fin 3×Fin 3,(∫⁻x in E,ENNReal.ofReal ‖tileOutput (G k) ξ a c x‖)≤
      ENNReal.ofReal (K*e*μ*T.len):=by
    intro k
    have hmode:∀P∈G k,modeContains (tagMode k.1) P T:=by
      intro P hp
      have H:modeTag P T=k.1:=congrArg Prod.fst (mem_filter.mp hp).2
      rw [←H]
      exact modeTag_sound P T
    have hs:=H0 ρ S (G k) T M hsep (hG k) hbounded E hE ξ a hξ ha hm μ e hμ he hD c hC
    refine (actual_local_partition_bound E hE ξ a c hξ ha).trans ?_
    by_cases hk:k.1=0
    · have hlac:∀P∈G k,modeContains .lacunary P T:=by simpa [tagMode,hk] using hmode
      have hl:=H1 ρ S (G k) T M hsep (hG k) hT hlac hbounded E hE ξ a hξ ha hm μ e hμ he hD c hC
      refine (add_le_add hs hl).trans ?_
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold K
      nlinarith [mul_nonneg hC2.le (show 0≤e*μ*T.len by positivity)]
    · have ho:∀P∈G k,lOverlaps P T:=by
        intro P hp
        apply modeTag_overlap
        have H:modeTag P T=k.1:=congrArg Prod.fst (mem_filter.mp hp).2
        rw [H]
        exact hk
      let j:ℤ:=(k.2.val:ℤ)-1
      have hj:-1≤j∧j≤1:=by
        have hk2:=k.2.isLt
        unfold j
        omega
      have hoff:∀P∈G k,freqOffset P T=j:=by
        intro P hp
        have H:offsetTag P T=k.2:=congrArg Prod.snd (mem_filter.mp hp).2
        unfold j
        rw [←H]
        exact offsetTag_sound (ho P hp)
      have hl:=H2 ρ S (G k) T M (tagMode k.1) hsep (hG k) hT hmode ho j hj hoff hbounded
        E hE ξ a hξ ha hm μ e hμ he hD c hC
      refine (add_le_add hs hl).trans ?_
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold K
      nlinarith [mul_nonneg hC1.le (show 0≤e*μ*T.len by positivity)]
  have hEq:∀x,tileOutput B ξ a c x=∑ k:Fin 3×Fin 3,tileOutput (G k) ξ a c x:=by
    intro x
    unfold tileOutput G
    symm
    exact Finset.sum_fiberwise_of_maps_to (s:=B) (t:=Finset.univ)
      (g:=fun P:MultiTile ρ=>treeTag P T) (fun P _=>mem_univ (treeTag P T)) _
  have hpt:∀x,ENNReal.ofReal ‖tileOutput B ξ a c x‖≤
      ∑k:Fin 3×Fin 3,ENNReal.ofReal ‖tileOutput (G k) ξ a c x‖:=by
    intro x
    rw [hEq,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  refine ((lintegral_mono hpt).trans_eq (lintegral_finset_sum _ (fun k _=>ENNReal.measurable_ofReal.comp
    (tileOutput_measurable (G k) ξ a c hξ ha).norm))).trans ?_
  refine (Finset.sum_le_sum (fun k _=>hEst k)).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>by positivity)]
  congr 1
  simp [Fintype.card_prod] <;> ring

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.overlap_interval_Cauchy
#print axioms PlanarFourier.OST.integrate_local_constant
#print axioms PlanarFourier.OST.overlapLocal_average_bound
#print axioms PlanarFourier.OST.actual_overlap_long_tree_L1
#print axioms PlanarFourier.OST.actual_local_partition_bound
#print axioms PlanarFourier.OST.modeTag_sound
#print axioms PlanarFourier.OST.modeTag_overlap
#print axioms PlanarFourier.OST.offsetTag_sound
#print axioms PlanarFourier.OST.OST_tree_L1
