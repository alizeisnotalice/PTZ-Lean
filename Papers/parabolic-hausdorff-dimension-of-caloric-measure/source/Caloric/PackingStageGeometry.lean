import Caloric.PackingLattice
import Caloric.PackingCarrierHausdorff
import Caloric.ActualCoordinatePeriodicScale

/-! The exact physical source blocks: rho_j=2^-j; with k=j-1,
t_k=1-4^-k, d_k=rho^2. Map unscaled lattice into each real block.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Function Real
set_option maxHeartbeats 1200000

def packStageRadius (k:ℕ):ℝ≥0 := (1/2:ℝ≥0)^(k+1)
def packStageScale (k:ℕ):ℝ≥0 := (packStageRadius k)^2
def packStageStart (k:ℕ):ℝ := 1-(1/4:ℝ)^k

theorem packStageRadius_pos(k:ℕ):0<packStageRadius k:=pow_pos (by norm_num) _
theorem packStageScale_pos(k:ℕ):0<packStageScale k:=pow_pos (packStageRadius_pos k) _

theorem packStageStart_zero : packStageStart 0=0:=by simp [packStageStart]
theorem packStageStart_lt_one(k:ℕ):packStageStart k<1:=by
  unfold packStageStart
  have h:0<(1/4:ℝ)^k:=pow_pos (by norm_num) _
  linarith
theorem packStageStart_succ(k:ℕ):packStageStart (k+1)=packStageStart k+3*(packStageScale k:ℝ):=by
  have hd:(packStageScale k:ℝ)=(1/4:ℝ)^(k+1):=by
    unfold packStageScale packStageRadius
    push_cast
    rw [←pow_mul,mul_comm (k+1) 2,pow_mul]
    norm_num
  simp only [packStageStart,hd,pow_succ]
  ring

theorem packStageStart_mono:Monotone packStageStart:=by
  apply monotone_nat_of_le_succ
  intro k
  rw [packStageStart_succ]
  have hd:0<(packStageScale k:ℝ):=packStageScale_pos k
  linarith

theorem packStageStart_tendsto:Tendsto packStageStart atTop (𝓝 1):=by
  change Tendsto (fun k:ℕ=>1-(1/4:ℝ)^k) atTop (𝓝 1)
  simpa using
    ((tendsto_const_nhds:Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/4) (by norm_num)))

def packStageMap {n:ℕ}(k:ℕ)(z:SpaceTime n):SpaceTime n:=
  actualBlockTranslate 0 (packStageStart k) (actualParabolicDenormalize (packStageScale k) z)

def packStageInverse {n:ℕ}(k:ℕ)(z:SpaceTime n):SpaceTime n:=
  actualParabolicNormalize (packStageScale k) (actualBlockTranslate 0 (-packStageStart k) z)

theorem packStageMap_continuous {n:ℕ}(k:ℕ):Continuous (@packStageMap n k):=
  (actualBlockTranslate_continuous _ _).comp (actualParabolicDenormalize_continuous _)
theorem packStageInverse_continuous {n:ℕ}(k:ℕ):Continuous (@packStageInverse n k):=
  (actualParabolicNormalize_continuous _).comp (actualBlockTranslate_continuous _ _)

theorem packStageInverse_map {n:ℕ}(k:ℕ)(z:SpaceTime n):
    packStageInverse k (packStageMap k z)=z:=by
  unfold packStageInverse packStageMap
  have h:=actualBlockTranslate_inverse (0:Spatial n) (packStageStart k)
    (actualParabolicDenormalize (packStageScale k) z)
  simp only [neg_zero] at h
  rw [h,actualParabolicNormalize_denormalize (packStageScale_pos k)]
theorem packStageMap_inverse {n:ℕ}(k:ℕ)(z:SpaceTime n):
    packStageMap k (packStageInverse k z)=z:=by
  unfold packStageInverse packStageMap
  rw [actualParabolicDenormalize_normalize (packStageScale_pos k)]
  simpa only [neg_zero] using actualBlockTranslate_inverse' (0:Spatial n) (packStageStart k) z

theorem packStageMap_dist {n:ℕ}(k:ℕ)(x y:SpaceTime n):
    dist (packStageMap k x) (packStageMap k y)=(packStageRadius k:ℝ)*dist x y:=by
  unfold packStageMap
  rw [(actualBlockTranslate_isometry (0:Spatial n) (packStageStart k)).dist_eq,
    actualParabolicDenormalize_dist (packStageScale_pos k)]
  simp [packStageScale,Real.sqrt_sq_eq_abs,abs_of_nonneg (packStageRadius k).2]

theorem packStageMap_time {n:ℕ}(k:ℕ)(z:SpaceTime n):
    timeValue (packStageMap k z).2=packStageStart k+(packStageScale k:ℝ)*timeValue z.2:=by
  simp [packStageMap,actualBlockTranslate,actualParabolicDenormalize,add_comm]

def packStageCopy {n:ℕ}(k:ℕ)(b:PackLatticeIndex n):Set (SpaceTime n):=
  packStageMap k '' packLatticeCopy b
def packStageSet (n:ℕ)(k:ℕ):Set (SpaceTime n):=
  packStageMap k '' packLatticeSet n

theorem packStageSet_iUnion {n:ℕ}(k:ℕ):
    packStageSet n k=⋃b:PackLatticeIndex n,packStageCopy k b:=by
  rw [packStageSet,packLatticeSet,Set.image_iUnion]
  rfl

theorem packStageCopy_compact {n:ℕ}(k:ℕ)(b:PackLatticeIndex n):
    IsCompact (packStageCopy k b):=(packLatticeCopy_compact b).image (packStageMap_continuous k)

theorem packStageSet_preimage {n:ℕ}(k:ℕ):
    packStageSet n k=packStageInverse k ⁻¹' packLatticeSet n:=by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change packStageInverse k (packStageMap k w)∈packLatticeSet n
    rwa [packStageInverse_map]
  · intro hz
    exact ⟨packStageInverse k z,hz,packStageMap_inverse k z⟩

theorem packStageSet_closed (n k:ℕ):IsClosed (packStageSet n k):=by
  rw [packStageSet_preimage]
  exact (packLatticeSet_closed n).preimage (packStageInverse_continuous k)

theorem packStageSet_time {n k:ℕ}{z:SpaceTime n}(hz:z∈packStageSet n k):
    timeValue z.2∈Icc (packStageStart k+(packStageScale k:ℝ))
      (packStageStart k+2*(packStageScale k:ℝ)):=by
  obtain ⟨w,hw,rfl⟩:=hz
  rw [packStageMap_time]
  have h:=packLatticeSet_time hw
  have hD:0≤(packStageScale k:ℝ):=(packStageScale k).2
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hD,mul_le_mul_of_nonneg_left h.2 hD]

theorem packStageSet_time_inside {n k:ℕ}{z:SpaceTime n}(hz:z∈packStageSet n k):
    packStageStart k<timeValue z.2∧timeValue z.2<packStageStart (k+1):=by
  have h:=packStageSet_time hz
  have hp:0<(packStageScale k:ℝ):=packStageScale_pos k
  rw [packStageStart_succ]
  constructor <;> linarith [h.1,h.2]

def packRepeatedCarrier (n:ℕ):Set (SpaceTime n):=⋃k:ℕ,packStageSet n k
def packRepeatedDomain (n:ℕ):Set (SpaceTime n):=
  {z|timeValue z.2<1}∩(packRepeatedCarrier n)ᶜ

theorem packRepeatedCarrier_measurable (n:ℕ):MeasurableSet (packRepeatedCarrier n):=
  MeasurableSet.iUnion (fun k=>(packStageSet_closed n k).measurableSet)

theorem packRepeatedDomain_open (n:ℕ):IsOpen (packRepeatedDomain n):=by
  -- Each point of t<1 is below some finite block boundary. Later
  -- blocks there are absent by their exact chronological lower end.
  let U(m:ℕ):Set (SpaceTime n):={z|timeValue z.2<packStageStart m}∩
    (⋃k ∈ Finset.range m,packStageSet n k)ᶜ
  have hEq:packRepeatedDomain n=⋃m,U m:=by
    ext z
    constructor
    · intro hz
      have ht:timeValue z.2<1:=hz.1
      obtain ⟨m,hm⟩:=(packStageStart_tendsto.eventually (Ioi_mem_nhds ht)).exists
      exact mem_iUnion.mpr ⟨m,hm,fun hw=>hz.2 (by
        obtain ⟨k,hk,hM⟩:=mem_iUnion₂.mp hw;exact mem_iUnion.mpr ⟨k,hM⟩)⟩
    · intro hz
      obtain ⟨m,ht,hNo⟩:=mem_iUnion.mp hz
      change timeValue z.2<packStageStart m at ht
      refine ⟨ht.trans (packStageStart_lt_one m),?_⟩
      rintro h
      obtain ⟨k,hk⟩:=mem_iUnion.mp h
      have hkm:k<m:=by
        by_contra! hge
        have hLow:packStageStart m≤packStageStart k:=packStageStart_mono hge
        linarith [(packStageSet_time_inside hk).1]
      exact hNo (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hkm,hk⟩)
  rw [hEq]
  apply isOpen_iUnion
  intro m
  apply IsOpen.inter (isOpen_lt (continuous_timeValue.comp continuous_snd) continuous_const)
  exact (isClosed_biUnion_finset (fun k _=>packStageSet_closed n k)).isOpen_compl

theorem packRepeatedDomain_origin (n:ℕ):originST n∈packRepeatedDomain n:=by
  refine ⟨by change (0:ℝ)<1;norm_num,?_⟩
  rintro h
  obtain ⟨k,hk⟩:=mem_iUnion.mp h
  have h0:0≤packStageStart k:=by rw [←packStageStart_zero];exact packStageStart_mono (Nat.zero_le _)
  have hT:= (packStageSet_time_inside hk).1
  change packStageStart k<0 at hT
  linarith

theorem packRepeatedDomain_compl_nonempty(n:ℕ):(packRepeatedDomain n)ᶜ.Nonempty:=by
  refine ⟨(0,timeMake 1),?_⟩
  intro h
  have hT:(1:ℝ)<1:=h.1
  exact lt_irrefl _ hT

theorem packStageCopy_dimH {n:ℕ}(hn:0<n)(k:ℕ)(b:PackLatticeIndex n):
    dimH (packStageCopy k b)≤(n:ℝ≥0∞):=by
  have hLip:LipschitzWith (packStageRadius k) (@packStageMap n k):=
    LipschitzWith.of_dist_le_mul (fun x y=>(packStageMap_dist k x y).le)
  exact (hLip.dimH_image_le _).trans (by
    rw [packLatticeCopy,(actualBlockTranslate_isometry (packLatticeShift b) 0).dimH_image]
    exact packSet_dimH_le hn)

theorem packRepeatedCarrier_dimH {n:ℕ}(hn:0<n):
    dimH (packRepeatedCarrier n)≤(n:ℝ≥0∞):=by
  unfold packRepeatedCarrier
  rw [dimH_iUnion]
  apply iSup_le
  intro k
  rw [packStageSet_iUnion,dimH_iUnion]
  exact iSup_le fun b=>packStageCopy_dimH hn k b

end Caloric.Actual
