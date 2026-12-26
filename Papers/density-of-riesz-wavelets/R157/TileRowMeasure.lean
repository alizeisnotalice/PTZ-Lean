import R157.ActualFrequencyChart
import R157.ActualFrequencyCuts
namespace R157
open Set Filter MeasureTheory Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}{D:DilationData d}

lemma tileFreq_nonempty (T:TileData D):Nonempty (TileFreq T):=by
  by_contra! H
  have hE:waveletTile T=∅:=Set.eq_empty_iff_forall_notMem.2 (fun x hx=>H.false ⟨x,hx⟩)
  have H:=tile_mass_one T
  rw [hE,measure_empty] at H
  exact zero_ne_one H

def tileRepGlobal (T:TileData D):X (d+1)→TileFreq T:=
  Function.extend Subtype.val (tileResidueEquiv T).symm (fun _=>Classical.choice (tileFreq_nonempty T))
lemma tileRepGlobal_measurable (T:TileData D):Measurable (tileRepGlobal T):=
  (MeasurableEmbedding.subtype_coe (goodCube_measurable D.B)).measurable_extend
    (tileResidueEquiv T).symm.measurable measurable_const
lemma tileRepGlobal_apply (T:TileData D)(q:GoodQ D):
    tileRepGlobal T q.1=(tileResidueEquiv T).symm q:=
  Subtype.coe_injective.extend_apply _ _ _
def representative (T:TileData D)(x:X (d+1)):TileFreq T:=tileRepGlobal T (residue x)
lemma representative_measurable (T:TileData D):Measurable (representative T):=(tileRepGlobal_measurable T).comp residue_measurable
lemma representative_residue (T:TileData D)(x:X (d+1)):representative T (residue x)=representative T x:=by unfold representative;rw [residue_idempotent]
lemma representative_ae_in_cube (T:TileData D)(g:TileFreq T→ℝ≥0∞):
    (∫⁻ x in closedCube (d+1),g (tileRepGlobal T x))=∫⁻ w,g w ∂tileFreqVolume T:=by
  have hConull:closedCube (d+1) =ᵐ[volume] goodCube D.B:=by
    filter_upwards [show ∀ᵐ x ∂volume,x∈goodFreq D.B by rw [ae_iff];exact goodFreq_conull D.B] with x hx
    constructor
    · intro h
      refine ⟨hx,fun i=>⟨?_,(h i).2⟩⟩
      exact lt_of_le_of_ne (h i).1 (fun he=>goodFreq_no_half D.B hx i (-1) (by rw [←he];norm_num))
    · exact fun h i=>⟨(h.2 i).1.le,(h.2 i).2⟩
  rw [Measure.restrict_congr_set hConull]
  rw [←lintegral_subtype_comap (goodCube_measurable D.B)]
  have he:(fun q:GoodQ D=>g (tileRepGlobal T q.1))=fun q=>g ((tileResidueEquiv T).symm q):=by funext q;rw [tileRepGlobal_apply]
  rw [he]
  exact (tileResidueEquiv_measurePreserving T).symm.lintegral_comp_emb (tileResidueEquiv T).symm.measurableEmbedding g

lemma receiver_as_representative (T:TileData D)(l:ℕ)(w:TileFreq T):
    representative T ((D.B^l) w.1)=receivingTile T l w:=tileRepGlobal_apply T (dilateResidue T l w)

lemma dilateTile_measurePreserving (T:TileData D)(l:ℕ):
    MeasurePreserving (fun w:TileFreq T=>(D.B^l) w.1)
      (ENNReal.ofReal ((detAbs D.B)^l)•tileFreqVolume T)
      (volume.restrict ((D.B^l) '' waveletTile T)):=by
  have hEmb:MeasurableEmbedding (fun w:TileFreq T=>(D.B^l) w.1):=
    (aut_measurableEmbedding _).comp (MeasurableEmbedding.subtype_coe (waveletTile_measurable T))
  refine ⟨hEmb.measurable,Measure.ext (fun s hs=>?_ )⟩
  rw [hEmb.map_apply,Measure.smul_apply,tileFreqVolume,(MeasurableEmbedding.subtype_coe (waveletTile_measurable T)).comap_apply,
    Measure.restrict_apply hs,←detAbs_pow,smul_eq_mul,←dilation_image_measure]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨w,hw,he⟩,hy⟩
    have H:(D.B^l) w.1=x:=by rw [he,hy]
    exact ⟨H ▸ hw,w.1,w.2,H⟩
  · rintro ⟨h,w,hw,he⟩
    refine ⟨w,⟨⟨w,hw⟩,?_ ,rfl⟩,he⟩
    change (D.B^l) w∈s
    rwa [he]

lemma positive_tile_pairwise_disjoint (T:TileData D):
    Pairwise (fun l k:ℕ=>Disjoint ((D.B^l) '' waveletTile T) ((D.B^k) '' waveletTile T)):=by
  intro l k hlk
  apply Set.disjoint_left.mpr
  rintro x ⟨w,hw,rfl⟩ ⟨v,hv,he⟩
  have H:physicalChart T (k,⟨v,hv⟩)=physicalChart T (l,⟨w,hw⟩):=by simpa only [physicalChart,zpow_natCast] using he
  have hEq:((k:ℤ))=l:=congrArg Prod.fst (physicalChart_injective T H)
  exact hlk (by exact_mod_cast hEq.symm)

/-- Exact cross-level energy receiver for a bounded target. All
indices refer to actual disjoint expansive tiles. -/
theorem finite_tile_row_energy (T:TileData D)(L:Finset ℕ)(h:X (d+1)→ℂ)
    (hh:Measurable h){K:Set (X (d+1))}{R M:ℝ}{n:ℕ}
    (hKme:MeasurableSet K)(hK:∀x∈K,‖x‖≤R)(hN:R+1≤n)(hM:0≤M)(hBound:∀x,‖h x‖≤M)(hSupp:∀x∉K,h x=0)
    (g:TileFreq T→ℝ≥0∞)(hg:Measurable g):
    (∑l∈L,∫⁻ w,ENNReal.ofReal ((detAbs D.B)^l)*
      ENNReal.ofReal (‖h ((D.B^l) w.1)‖^2)*g (receivingTile T l w) ∂tileFreqVolume T)
      ≤ENNReal.ofReal (M^2)*(latticeBox (d+1) n).card*(∫⁻ w,g w ∂tileFreqVolume T):=by
  let G:X (d+1)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖h x‖^2)*g (representative T x)
  have hG:Measurable G:=((hh.norm.pow_const 2).ennreal_ofReal).mul (hg.comp (representative_measurable T))
  have hRow:∀l:ℕ,(∫⁻ w,ENNReal.ofReal ((detAbs D.B)^l)*
      ENNReal.ofReal (‖h ((D.B^l) w.1)‖^2)*g (receivingTile T l w) ∂tileFreqVolume T)=
      ∫⁻ x in (D.B^l) '' waveletTile T,G x:=by
    intro l
    have H:=dilateTile_measurePreserving T l
    rw [←H.lintegral_comp hG,lintegral_smul_measure,smul_eq_mul]
    have hMe:Measurable (fun w:TileFreq T=>G ((D.B^l) w.1)):=hG.comp H.measurable
    rw [←lintegral_const_mul _ hMe]
    apply lintegral_congr
    intro w
    rw [←receiver_as_representative]
    unfold G
    rw [mul_assoc]
  rw [Finset.sum_congr rfl (fun l _=>hRow l)]
  rw [←lintegral_biUnion_finset (fun l hl k hk hlk=>positive_tile_pairwise_disjoint T hlk)
    (fun l hl=>(aut_measurableEmbedding _).measurableSet_image.mpr (waveletTile_measurable T))]
  have hGle:∀x,G x≤K.indicator (fun x=>ENNReal.ofReal (M^2)*g (representative T x)) x:=by
    intro x
    by_cases hX:x∈K
    · rw [Set.indicator_of_mem hX]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hM).2 (hBound x))) _
    · rw [Set.indicator_of_notMem hX]
      unfold G
      simp [hSupp x hX]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  refine (lintegral_mono hGle).trans ?_
  rw [lintegral_indicator]
  · have hMe:Measurable (fun x=>g (representative T x)):=hg.comp (representative_measurable T)
    rw [lintegral_const_mul _ hMe]
    have h:=periodic_integral_bound hK hN (fun x=>g (tileRepGlobal T x))
    rw [representative_ae_in_cube T g] at h
    rw [mul_assoc]
    exact mul_le_mul_right h _
  · exact hKme
end
end R157
