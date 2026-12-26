import Mathlib.MeasureTheory.Measure.Count
import R157.ActualDoubleTileFull
import R157.ReceiverFoundations
namespace R157
open Set MeasureTheory
open scoped ENNReal
noncomputable section
variable {d:ℕ}{D:DilationData d}

/-- Literal lattice-translate tiling, in addition to the equivalent
residue bijection used in the construction. -/
theorem actual_waveletTile_unique_translate (T:TileData D){x:X (d+1)}(hx:x∈goodFreq D.B):
    ∃!k:ZVec (d+1),x-latticeVec k∈waveletTile T:=by
  have hq:residue x∈goodCube D.B:=goodFreq_residue D.B hx
  rw [←tile_residue_partition T] at hq
  obtain ⟨w,hw,he⟩:=hq
  obtain ⟨k,hk⟩:=(residue_same w x).1 he
  have hkw:x-latticeVec k=w:=by rw [hk,add_sub_cancel_right]
  refine ⟨k,?_ ,?_⟩
  · change x-latticeVec k∈waveletTile T
    rw [hkw]; exact hw
  intro l hl
  have hR:∀v:ZVec (d+1),residue (x-latticeVec v)=residue x:=by
    intro v;rw [sub_eq_add_neg,←latticeVec_neg,residue_period]
  have hEq:x-latticeVec l=x-latticeVec k:=
    waveletTile_residue_injective T hl (by rw [hkw];exact hw) (by rw [hR,hR])
  have hL:latticeVec l=latticeVec k:=by
    have h:=congrArg (fun z:X (d+1)=>x-z) hEq
    simpa only [sub_sub_cancel] using h
  exact latticeVec_injective hL
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}

def torusVol (d:ℕ):Measure (Torus d):=Measure.pi (fun _:Fin d=>AddCircle.haarAddCircle)
lemma openCube_torus_measure (s:Set (Torus d))(hs:MeasurableSet s):
    volume ((openCube d)∩torusReduction ⁻¹' s)=torusVol d s:=by
  let a:Fin d→ℝ:=fun _=> -1/2
  let I: Set (Fin d→ℝ):={x|∀i, x i∈Ioc (a i) (a i+1)}
  let t:(Fin d→ℝ)→Torus d:=fun x i=>(x i:UnitAddCircle)
  have hI:MeasurableSet I:=MeasurableSet.univ_pi' (fun i=>measurableSet_Ioc)
  have hT:Measurable t:=Measurable.of_eval (fun i=>AddCircle.measurable_mk'.comp (measurable_pi_apply i))
  let e:=UnitAddTorus.measurableEquivPiIoc a
  have H:(volume.comap (Subtype.val: I→(Fin d→ℝ))) (e.symm ⁻¹' s)=torusVol d s:=
    (UnitAddTorus.measurePreserving_equivPiIoc a).symm.measure_preimage hs.nullMeasurableSet
  rw [(MeasurableEmbedding.subtype_coe hI).comap_apply] at H
  have he:((Subtype.val:I→(Fin d→ℝ)) '' (e.symm ⁻¹' s))=t ⁻¹' s∩I:=by
    ext x
    constructor
    · rintro ⟨w,hw,hx⟩
      subst x
      exact ⟨hw,w.property⟩
    · rintro ⟨hx,hI⟩
      exact ⟨⟨x,hI⟩,hx,rfl⟩
  rw [he] at H
  have hp:MeasurableSet (t⁻¹' s∩I):=(hT hs).inter hI
  have hM:volume (WithLp.ofLp ⁻¹' (t⁻¹' s∩I):Set (X d))=torusVol d s:=by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hp.nullMeasurableSet,H]
  have hEq:(WithLp.ofLp ⁻¹' (t⁻¹' s∩I):Set (X d))=ᵐ[volume] openCube d∩torusReduction ⁻¹' s:=by
    have hGood:∀ᵐ x:X d ∂volume,x∉badLattice d:=by
      rw [ae_iff];simpa using badLattice_null d
    filter_upwards [hGood] with x hx
    change (t (WithLp.ofLp x)∈s ∧ ∀ i,x i∈Ioc (-1/2:ℝ) (-1/2+1))↔(x∈openCube d∧torusReduction x∈s)
    have hTor:t (WithLp.ofLp x)=torusReduction x:=rfl
    rw [hTor,and_comm]
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro i
      have H:=h.1 i
      refine ⟨H.1,?_⟩
      have H2:x i≤1/2:=by linarith [H.2]
      refine lt_of_le_of_ne H2 (fun he=>hx ?_)
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨1,by simpa using he⟩⟩
    · intro h
      refine ⟨?_,h.2⟩
      intro i
      exact ⟨(h.1 i).1,by linarith [(h.1 i).2]⟩
  exact (measure_congr hEq).symm.trans hM
lemma goodCube_torus_measure (B:Aut (d+1))(s:Set (Torus (d+1)))(hs:MeasurableSet s):
    volume (goodCube B∩torusReduction ⁻¹' s)=torusVol (d+1) s:=by
  rw [goodCube,Set.inter_assoc,Set.inter_comm (goodFreq B),measure_inter_conull (goodFreq_conull B),openCube_torus_measure s hs]

variable {D:DilationData d}
abbrev TileFreq (T:TileData D):= ↥(waveletTile T)
def tileFreqVolume (T:TileData D):Measure (TileFreq T):=volume.comap Subtype.val
def tileTorus (T:TileData D)(w:TileFreq T):Torus (d+1):=torusReduction w.1
lemma tileTorus_measurePreserving (T:TileData D):MeasurePreserving (tileTorus T) (tileFreqVolume T) (torusVol (d+1)):=by
  let coeW:=MeasurableEmbedding.subtype_coe (waveletTile_measurable T)
  have hMe:Measurable (tileTorus T):=torusReduction_measurable.comp measurable_subtype_coe
  refine ⟨hMe,Measure.ext (fun s hs=>?_ )⟩
  rw [Measure.map_apply hMe hs,tileFreqVolume,coeW.comap_apply]
  have he:Subtype.val '' (tileTorus T ⁻¹' s)=waveletTile T∩torusReduction ⁻¹' s:=by
    ext x
    exact ⟨fun ⟨w,hw,hx⟩=>hx ▸ ⟨w.2,hw⟩,fun h=>⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [he]
  let Q:=waveletTile T∩torusReduction ⁻¹' s
  have hQ:MeasurableSet Q:=(waveletTile_measurable T).inter (torusReduction_measurable hs)
  have hR:=residue_measurable_image_measure hQ ((waveletTile_residue_injective T).mono inter_subset_left)
  have hImage:residue '' Q=goodCube D.B∩torusReduction ⁻¹' s:=by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨tile_residue_partition T ▸ Set.mem_image_of_mem _ hw.1,by rw [Set.mem_preimage,torusReduction_residue];exact hw.2⟩
    · rintro ⟨hx,ht⟩
      rw [←tile_residue_partition T] at hx
      obtain ⟨w,hw,rfl⟩:=hx
      exact ⟨w,⟨hw,by simpa only [Set.mem_preimage,torusReduction_residue] using ht⟩,rfl⟩
  change volume Q=torusVol (d+1) s
  rw [←hR.2,hImage,goodCube_torus_measure D.B s hs]

/-- Actual translation tiling sends the physical tile to Haar torus
without any density or orthogonality assumption. -/
lemma tileTorus_injective (T:TileData D):Function.Injective (tileTorus T):=by
  intro x y h
  apply Subtype.ext
  apply waveletTile_residue_injective T x.2 y.2
  have hX:residue x.1∈openCube (d+1):=(goodFreq_residue D.B (tile_freq_good T x.2)).2
  have hY:residue y.1∈openCube (d+1):=(goodFreq_residue D.B (tile_freq_good T y.2)).2
  have hEq:torusReduction (residue x.1)=torusReduction (residue y.1):=by
    rw [torusReduction_residue,torusReduction_residue];exact h
  apply WithLp.ofLp_injective
  funext i
  have hi:=congrArg (fun v:Torus (d+1)=>v i) hEq
  have hz:(((residue x.1 i-residue y.1 i:ℝ)):UnitAddCircle)=0:=by
    rw [AddCircle.coe_sub];exact sub_eq_zero.mpr hi
  obtain ⟨n,hn⟩:=(AddCircle.coe_eq_zero_iff 1).1 hz
  have hN:(n:ℝ)=residue x.1 i-residue y.1 i:=by simpa using hn
  have hLo:(-1:ℝ)<n:=by linarith [(hX i).1,(hY i).2]
  have hHi:(n:ℝ)<1:=by linarith [(hX i).2,(hY i).1]
  have h0:n=0:=by
    have Hlo:(-1:ℤ)<n:=by exact_mod_cast hLo
    have Hhi:n<1:=by exact_mod_cast hHi
    omega
  rw [h0,Int.cast_zero] at hN
  linarith
end
end R157
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}{D:DilationData d}
def tileResidueMap (T:TileData D)(w:TileFreq T):GoodQ D:=
  ⟨residue w.1,goodFreq_residue D.B (tile_freq_good T w.2)⟩
lemma tileResidueMap_bijective (T:TileData D):Function.Bijective (tileResidueMap T):=by
  constructor
  · intro w v h
    exact Subtype.ext (waveletTile_residue_injective T w.2 v.2 (congrArg Subtype.val h))
  · intro q
    have h:q.1∈residue '' waveletTile T:=by rw [tile_residue_partition T];exact q.2
    obtain ⟨w,hw,he⟩:=h
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
lemma tileResidueMap_measurable (T:TileData D):Measurable (tileResidueMap T):=
  (residue_measurable.comp measurable_subtype_coe).subtype_mk
lemma tileResidueMap_embedding (T:TileData D):MeasurableEmbedding (tileResidueMap T):=by
  letI:StandardBorelSpace (TileFreq T):=(waveletTile_measurable T).standardBorel
  exact (tileResidueMap_measurable T).measurableEmbedding (tileResidueMap_bijective T).1
def tileResidueEquiv (T:TileData D):TileFreq T≃ᵐGoodQ D where
  toEquiv:=Equiv.ofBijective (tileResidueMap T) (tileResidueMap_bijective T)
  measurable_toFun:=tileResidueMap_measurable T
  measurable_invFun:=by
    apply (tileResidueMap_embedding T).measurable_comp_iff.mp
    have h:tileResidueMap T ∘ (Equiv.ofBijective (tileResidueMap T) (tileResidueMap_bijective T)).symm=id:=by
      funext x
      exact (Equiv.ofBijective (tileResidueMap T) (tileResidueMap_bijective T)).apply_symm_apply x
    rw [h]
    exact measurable_id

lemma tileResidueEquiv_measurePreserving (T:TileData D):MeasurePreserving (tileResidueEquiv T) (tileFreqVolume T) (qVolume D):=by
  refine ⟨(tileResidueEquiv T).measurable,Measure.ext (fun s hs=>?_ )⟩
  rw [Measure.map_apply (tileResidueEquiv T).measurable hs,tileFreqVolume,
    (MeasurableEmbedding.subtype_coe (waveletTile_measurable T)).comap_apply,qVolume_apply]
  let S:=Subtype.val '' ((tileResidueEquiv T) ⁻¹' s)
  have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe (waveletTile_measurable T)).measurableSet_image.mpr ((tileResidueEquiv T).measurable hs)
  have hSub:S⊆waveletTile T:=fun x ⟨w,_,he⟩=>he ▸ w.2
  have hR:=residue_measurable_image_measure hS ((waveletTile_residue_injective T).mono hSub)
  have he:residue '' S=Subtype.val '' s:=by
    ext x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨tileResidueEquiv T w,hw,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨((tileResidueEquiv T).symm q).1,⟨(tileResidueEquiv T).symm q,?_ ,rfl⟩,?_⟩
      · rw [Set.mem_preimage,MeasurableEquiv.apply_symm_apply];exact hq
      · exact congrArg Subtype.val ((tileResidueEquiv T).apply_symm_apply q)
  change volume S=volume (Subtype.val '' s)
  rw [←hR.2,he]

def dilateResidue (T:TileData D)(l:ℕ)(w:TileFreq T):GoodQ D:=
  ⟨residue ((D.B^l) w.1),goodFreq_residue D.B (by simpa only [zpow_natCast] using goodFreq_zpow D.B (tile_freq_good T w.2) (l:ℤ))⟩
lemma dilateResidue_measurable (T:TileData D)(l:ℕ):Measurable (dilateResidue T l):=
  (residue_measurable.comp ((D.B^l).continuous.measurable.comp measurable_subtype_coe )).subtype_mk
def receivingTile (T:TileData D)(l:ℕ)(w:TileFreq T):TileFreq T:=(tileResidueEquiv T).symm (dilateResidue T l w)
lemma receivingTile_measurable (T:TileData D)(l:ℕ):Measurable (receivingTile T l):=
  (tileResidueEquiv T).symm.measurable.comp (dilateResidue_measurable T l)
lemma receivingTile_residue (T:TileData D)(l:ℕ)(w:TileFreq T):
    residue (receivingTile T l w).1=residue ((D.B^l) w.1):=
  congrArg Subtype.val ((tileResidueEquiv T).apply_symm_apply (dilateResidue T l w))
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}{D:DilationData d}

lemma tileTorus_embedding (T:TileData D):MeasurableEmbedding (tileTorus T):=by
  letI : StandardBorelSpace (TileFreq T):=(waveletTile_measurable T).standardBorel
  exact (tileTorus_measurePreserving T).measurable.measurableEmbedding (tileTorus_injective T)
lemma tileFreqVolume_univ (T:TileData D):tileFreqVolume T Set.univ=1:=by
  rw [tileFreqVolume,(MeasurableEmbedding.subtype_coe (waveletTile_measurable T)).comap_apply,
    Set.image_univ,Subtype.range_coe,tile_mass_one]
instance (T:TileData D):IsFiniteMeasure (tileFreqVolume T):=⟨by rw [tileFreqVolume_univ];exact ENNReal.one_lt_top⟩
abbrev TileL2 (T:TileData D):=Lp ℂ 2 (tileFreqVolume T)
def tileFourierL2 (T:TileData D):Lp ℂ 2 (torusVol (d+1)) ≃ₗᵢ[ℂ] TileL2 T:=
  measureEmbedding_L2_equiv (tileTorus_embedding T) (tileTorus_measurePreserving T)
def tileFourierBasis (T:TileData D):HilbertBasis (ZVec (d+1)) ℂ (TileL2 T):=
  by
  let b : HilbertBasis (ZVec (d+1)) ℂ (Lp ℂ 2 (torusVol (d+1))) :=
    mFourierBasis (d:=Fin (d+1))
  exact HilbertBasis.ofRepr ((tileFourierL2 T).symm.trans b.repr)
lemma tileFourierBasis_ae (T:TileData D)(k:ZVec (d+1)):
    tileFourierBasis T k=ᵐ[tileFreqVolume T] fun w=>mFourier k (torusReduction w.1):=by
  change tileFourierL2 T (mFourierBasis k)=ᵐ[tileFreqVolume T] _
  refine (measureEmbedding_L2_equiv_apply (tileTorus_embedding T) (tileTorus_measurePreserving T) _).trans ?_
  apply (tileTorus_measurePreserving T).quasiMeasurePreserving.ae_eq
  rw [coe_mFourierBasis]
  exact coeFn_mFourierLp 2 k
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}{D:DilationData d}

abbrev TileChart (T:TileData D):=ℤ×TileFreq T
def tileChartVolume (T:TileData D):Measure (TileChart T):=Measure.count.prod (tileFreqVolume T)
def scaleAmp (D:DilationData d)(j:ℤ):ℝ:=Real.sqrt ((detAbs D.B)^j)
lemma scaleAmp_pos (D:DilationData d)(j:ℤ):0<scaleAmp D j:=
  Real.sqrt_pos.2 (zpow_pos (detAbs_pos _) _)
lemma scaleAmp_sq (D:DilationData d)(j:ℤ):scaleAmp D j^2=(detAbs D.B)^j:=
  Real.sq_sqrt (zpow_nonneg (detAbs_pos _).le _)
def scaleAmpChart (T:TileData D)(z:TileChart T):ℝ:=scaleAmp D z.1
lemma scaleAmpChart_measurable (T:TileData D):Measurable (scaleAmpChart T):=(measurable_of_countable (scaleAmp D)).comp measurable_fst
def physicalChart (T:TileData D)(z:TileChart T):X (d+1):=(D.B^z.1) z.2.1
lemma physicalChart_good (T:TileData D)(z:TileChart T):physicalChart T z∈goodFreq D.B:=
  goodFreq_zpow D.B (tile_freq_good T z.2.2) _
lemma physicalChart_measurable (T:TileData D):Measurable (physicalChart T):=by
  intro s hs
  have he:physicalChart T ⁻¹' s=⋃j:ℤ, Prod.fst ⁻¹' {j}∩Prod.snd ⁻¹' (Subtype.val ⁻¹' (D.B^j) ⁻¹' s):=by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨z.1,rfl,h⟩
    · intro h
      obtain ⟨j,hj,hh⟩:=Set.mem_iUnion.mp h
      change z.1=j at hj
      simpa [physicalChart,hj] using hh
  rw [he]
  exact MeasurableSet.iUnion (fun j=>(measurable_fst (measurableSet_singleton j)).inter
    (measurable_snd (measurable_subtype_coe ((D.B^j).continuous.measurable hs))))
lemma physicalChart_injective (T:TileData D):Function.Injective (physicalChart T):=by
  intro z y h
  have hX:=physicalChart_good T z
  obtain ⟨j,hj,hUnique⟩:=actual_waveletTile_unique_dilate T hX
  have h1:(D.B^(-z.1)) (physicalChart T z)=z.2.1:=by rw [physicalChart,←aut_mul_apply,←zpow_add,neg_add_cancel,zpow_zero];rfl
  have h2:(D.B^(-y.1)) (physicalChart T z)=y.2.1:=by rw [h,physicalChart,←aut_mul_apply,←zpow_add,neg_add_cancel,zpow_zero];rfl
  have H1:(D.B^(-z.1)) (physicalChart T z)∈waveletTile T:=by rw [h1];exact z.2.2
  have H2:(D.B^(-y.1)) (physicalChart T z)∈waveletTile T:=by rw [h2];exact y.2.2
  have hz:z.1=j:=hUnique z.1 H1
  have hy:y.1=j:=hUnique y.1 H2
  have he:z.1=y.1:=hz.trans hy.symm
  apply Prod.ext he
  apply Subtype.ext
  rw [he] at h1
  exact h1.symm.trans h2
lemma physicalChart_range (T:TileData D):Set.range (physicalChart T)=goodFreq D.B:=by
  apply le_antisymm
  · rintro x ⟨z,hz⟩
    rw [←hz]
    exact physicalChart_good T z
  intro x hx
  obtain ⟨j,hj,_⟩:=actual_waveletTile_unique_dilate T hx
  refine ⟨(j,⟨(D.B^(-j)) x,hj⟩),?_⟩
  rw [physicalChart,←aut_mul_apply,←zpow_add,add_neg_cancel,zpow_zero];rfl
lemma physicalChart_embedding (T:TileData D):MeasurableEmbedding (physicalChart T):=by
  letI:StandardBorelSpace (TileFreq T):=(waveletTile_measurable T).standardBorel
  exact (physicalChart_measurable T).measurableEmbedding (physicalChart_injective T)
/-- Exact scale disintegration: weighted counting×tile volume is
the pullback of Lebesgue measure by the actual expansive chart. -/
theorem physicalChart_measurePreserving (T:TileData D):
    MeasurePreserving (physicalChart T) (weightMeasure (tileChartVolume T) (scaleAmpChart T)) volume:=by
  refine ⟨physicalChart_measurable T,Measure.ext (fun s hs=>?_ )⟩
  rw [Measure.map_apply (physicalChart_measurable T) hs,weightMeasure,
    withDensity_apply _ (physicalChart_measurable T hs)]
  have he:(∫⁻ z in physicalChart T ⁻¹' s,squaredDensity (scaleAmpChart T) z ∂tileChartVolume T)=
      ∑' j:ℤ,ENNReal.ofReal ((detAbs D.B)^j)*tileFreqVolume T {w| (D.B^j) w.1∈s}:=by
    rw [←lintegral_indicator (physicalChart_measurable T hs)]
    unfold tileChartVolume
    rw [lintegral_prod _ ( (squaredDensity_measurable _ (scaleAmpChart_measurable T)).indicator (physicalChart_measurable T hs)).aemeasurable,
      lintegral_count]
    apply tsum_congr
    intro j
    have hS:MeasurableSet {w:TileFreq T|(D.B^j) w.1∈s}:=(D.B^j).continuous.measurable.comp measurable_subtype_coe hs
    have hFun:(fun w:TileFreq T=>(physicalChart T ⁻¹' s).indicator (squaredDensity (scaleAmpChart T)) (j,w))=
      {w:TileFreq T|(D.B^j) w.1∈s}.indicator (fun _=>ENNReal.ofReal ((detAbs D.B)^j)):=by
      funext w
      by_cases h:(D.B^j) w.1∈s <;> simp [physicalChart,squaredDensity,scaleAmpChart,h,scaleAmp_sq]
    rw [hFun,lintegral_indicator_const hS]
  rw [he]
  have hMass:∀j:ℤ,ENNReal.ofReal ((detAbs D.B)^j)*tileFreqVolume T {w| (D.B^j) w.1∈s}=
      volume (s∩(D.B^j) '' waveletTile T):=by
    intro j
    rw [tileFreqVolume,(MeasurableEmbedding.subtype_coe (waveletTile_measurable T)).comap_apply,←detAbs_zpow,←dilation_image_measure]
    congr 1
    ext x
    constructor
    · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨hw,w.1,w.2,rfl⟩
    · rintro ⟨h,⟨w,hw,rfl⟩⟩
      exact ⟨w,⟨⟨w,hw⟩,h,rfl⟩,rfl⟩
  rw [tsum_congr hMass,←measure_iUnion]
  · rw [←Set.inter_iUnion]
    have hUn:⋃j:ℤ,(D.B^j) '' waveletTile T=goodFreq D.B:=by
      rw [←physicalChart_range T]
      ext x
      exact ⟨fun hx=>by obtain ⟨j,w,hw,rfl⟩:=Set.mem_iUnion.mp hx;exact ⟨(j,⟨w,hw⟩),rfl⟩,
        fun ⟨z,hz⟩=>by rw [←hz];exact Set.mem_iUnion.mpr ⟨z.1,z.2.1,z.2.2,rfl⟩⟩
    rw [hUn,measure_inter_conull (goodFreq_conull D.B)]
  · intro j k hjk
    apply Set.disjoint_left.mpr
    rintro x ⟨_,w,hw,rfl⟩ ⟨_,v,hv,he⟩
    have H:=physicalChart_injective T (show physicalChart T (k,⟨v,hv⟩)=physicalChart T (j,⟨w,hw⟩) from he)
    exact hjk (congrArg Prod.fst H).symm
  · intro j
    exact hs.inter ((aut_measurableEmbedding _).measurableSet_image.mpr (waveletTile_measurable T))

abbrev ChartL2 (T:TileData D):=Lp ℂ 2 (tileChartVolume T)
def physicalTileL2Equiv (T:TileData D):FreqL2 (d+1)≃ₗᵢ[ℂ] ChartL2 T:=
  (measureEmbedding_L2_equiv (physicalChart_embedding T) (physicalChart_measurePreserving T)).trans
    (weightedL2Equiv (tileChartVolume T) (scaleAmpChart T) (scaleAmpChart_measurable T) (fun z=>scaleAmp_pos D z.1))

end
end R157