import Directional.ActualCompactSegmentReceiver
import Directional.ActualIndicator
namespace Directional
open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
abbrev LiftPlane:=EVec 2
abbrev LiftChart (k:ℕ):=LiftPlane×(Fin k→ℝ)

def planarStrip (p b v:LiftPlane)(a:ℝ):Set LiftPlane:=
  (fun q:ℝ×ℝ=>p+q.1•b+q.2•v) '' (Icc 0 1 ×ˢ Icc a 1)
def planarStripUnion {I:Type*}(p b v:I→LiftPlane)(a:ℝ):Set LiftPlane:=⋃i,planarStrip (p i) (b i) (v i) a
def kernelBox (k:ℕ)(R:ℝ):Set (Fin k→ℝ):=Icc (fun _=> -R) (fun _=>R)
def liftedStrip {k:ℕ}(p b v:LiftPlane)(w:Fin k→ℝ)(R a:ℝ):Set (LiftChart k):=
  (fun q:(ℝ×ℝ)×(Fin k→ℝ)=>(p+q.1.1•b+q.1.2•v,q.2+q.1.2•w)) ''
    ((Icc 0 1 ×ˢ Icc a 1)×ˢ kernelBox k R)
def liftedStripUnion {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R a:ℝ):Set (LiftChart k):=
  ⋃ i,liftedStrip (p i) (b i) (v i) (w i) R a

lemma kernelBox_compact (k:ℕ)(R:ℝ):IsCompact (kernelBox k R):=isCompact_Icc
lemma kernelBox_volume {k:ℕ}{R:ℝ}(hR:0 ≤ R):volume.real (kernelBox k R)=(2*R)^k:=by
  rw [measureReal_def,kernelBox,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp [show R- -R=2*R by ring,ENNReal.toReal_ofReal (show 0 ≤ 2*R by positivity)]
lemma planarStrip_compact (p b v:LiftPlane)(a:ℝ):IsCompact (planarStrip p b v a):=
  ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop :Continuous (fun q:ℝ×ℝ=>p+q.1•b+q.2•v)))
lemma planarStripUnion_compact {I:Type*}[Finite I](p b v:I→LiftPlane)(a:ℝ):
    IsCompact (planarStripUnion p b v a):=isCompact_iUnion (fun i=>planarStrip_compact _ _ _ _)
lemma liftedStrip_compact {k:ℕ}(p b v:LiftPlane)(w:Fin k→ℝ)(R a:ℝ):
    IsCompact (liftedStrip p b v w R a):=
  (((isCompact_Icc.prod isCompact_Icc).prod (kernelBox_compact k R)).image (by fun_prop))
lemma liftedStripUnion_compact {I:Type*}[Finite I]{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R a:ℝ):
    IsCompact (liftedStripUnion p b v w R a):=isCompact_iUnion (fun i=>liftedStrip_compact _ _ _ _ _ _)

def planarTwoMap (b v:LiftPlane):(ℝ×ℝ)→ₗ[ℝ]LiftPlane where
  toFun q:=q.1•b+q.2•v
  map_add' x y:=by simp [add_smul];abel
  map_smul' r x:=by simp [smul_add,smul_smul]

lemma planarTwoMap_injective (b v:LiftPlane)(h:LinearIndependent ℝ ![b,v]):
    Function.Injective (planarTwoMap b v):=by
  intro x y hxy
  have H:(x.1-y.1)•b+(x.2-y.2)•v=0:=by
    change x.1•b+x.2•v=y.1•b+y.2•v at hxy
    rw [sub_smul,sub_smul]
    rw [show x.1•b-y.1•b+(x.2•v-y.2•v)=(x.1•b+x.2•v)-(y.1•b+y.2•v) by abel,hxy,sub_self]
  obtain ⟨h1,h2⟩:=((LinearIndependent.pair_iff).mp h) _ _ H
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

lemma planarStrip_positive (p b v:LiftPlane)(h:LinearIndependent ℝ ![b,v]){a:ℝ}(ha:a < 1):
    0 < volume.real (planarStrip p b v a):=by
  let B:=planarTwoMap b v
  let U:(ℝ×ℝ)≃ₗ[ℝ]LiftPlane:=B.linearEquivOfInjective (planarTwoMap_injective b v h)
    (by simp [Module.finrank_prod,finrank_euclideanSpace_fin])
  let Q:Set (ℝ×ℝ):=Ioo 0 1 ×ˢ Ioo a 1
  have hQo:IsOpen Q:=isOpen_Ioo.prod isOpen_Ioo
  have hQn:Q.Nonempty:=(nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr ha)
  let F:Set LiftPlane:=(fun x:LiftPlane=>p+x) '' (U '' Q)
  have hFo:IsOpen F:=(isOpenMap_add_left p) _ (linear_image_open U hQo)
  have hFn:F.Nonempty:=((hQn.image (U : (ℝ×ℝ)→LiftPlane)).image _)
  have hSub:F⊆planarStrip p b v a:=by
    rintro y ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩,by
      change p+q.1•b+q.2•v=p+(q.1•b+q.2•v)
      abel⟩
  have hFin:volume (planarStrip p b v a)≠⊤:=(planarStrip_compact p b v a).measure_lt_top.ne
  exact ENNReal.toReal_pos (ne_of_gt ((hFo.measure_pos volume hFn).trans_le (measure_mono hSub))) hFin
lemma planarStripUnion_positive {I:Type*}[Fintype I][Nonempty I](p b v:I→LiftPlane)
    (h:∀i,LinearIndependent ℝ ![b i,v i]){a:ℝ}(ha:a < 1):
    0 < volume.real (planarStripUnion p b v a):=by
  let i:I:=Classical.choice inferInstance
  exact (planarStrip_positive (p i) (b i) (v i) (h i) ha).trans_le
    (measureReal_mono (subset_iUnion (fun i=>planarStrip (p i) (b i) (v i) a) i)
      (planarStripUnion_compact p b v a).measure_lt_top.ne)

lemma liftedStrip_lower {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    {R C a:ℝ}(hC:0 ≤ C)(hA:0 ≤ a)(hW:∀i j,|w i j|≤C):
    planarStripUnion p b v a×ˢ kernelBox k (R-C)⊆liftedStripUnion p b v w R a:=by
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨q,hq,rfl⟩:=hi
  let z0:=z-q.2•w i
  have hz0:z0∈kernelBox k R:=by
    constructor <;> intro j
    · have H:=hz.1 j
      change -(R-C) ≤ z j at H
      have ht:0 ≤ q.2:=hA.trans hq.2.1
      have hT:|q.2*w i j|≤C:=by
        rw [abs_mul,abs_of_nonneg ht]
        calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
             _ ≤ _:=by simpa using hW i j
      change -R ≤ z j-q.2*w i j
      linarith [(abs_le.mp hT).1,(abs_le.mp hT).2]
    · have H:=hz.2 j
      change z j ≤ R-C at H
      have ht:0 ≤ q.2:=hA.trans hq.2.1
      have hT:|q.2*w i j|≤C:=by
        rw [abs_mul,abs_of_nonneg ht]
        calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
             _ ≤ _:=by simpa using hW i j
      change z j-q.2*w i j ≤ R
      linarith [(abs_le.mp hT).1,(abs_le.mp hT).2]
  exact mem_iUnion.mpr ⟨i,⟨(q,z0),⟨hq,hz0⟩,by dsimp [z0];simp⟩⟩

lemma liftedStrip_upper {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    {R C a:ℝ}(hA:0 ≤ a)(hW:∀i j,|w i j|≤C):
    liftedStripUnion p b v w R a⊆planarStripUnion p b v a×ˢ kernelBox k (R+C):=by
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩:=hi
  refine ⟨mem_iUnion.mpr ⟨i,⟨q,hq,rfl⟩⟩,?_⟩
  constructor <;> intro j
  · have H:=hz.1 j
    change -R ≤ z j at H
    have hT:|q.2*w i j|≤C:=by
      rw [abs_mul,abs_of_nonneg (hA.trans hq.2.1)]
      calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
           _ ≤ _:=by simpa using hW i j
    change -(R+C) ≤ z j+q.2*w i j
    linarith [(abs_le.mp hT).1]
  · have H:=hz.2 j
    change z j ≤ R at H
    have hT:|q.2*w i j|≤C:=by
      rw [abs_mul,abs_of_nonneg (hA.trans hq.2.1)]
      calc _ ≤ 1 * |w i j|:=mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)
           _ ≤ _:=by simpa using hW i j
    change z j+q.2*w i j ≤ R+C
    linarith [(abs_le.mp hT).2]

lemma actual_lift_segment_relation {I:Type*}{k:ℕ}(p b v:I→LiftPlane)(w:I→Fin k→ℝ)(R:ℝ)
    (x:LiftChart k)(hx:x∈liftedStripUnion p b v w R 0):
    ∃i c,centeredSegment c ((1/2:ℝ)•(v i,w i))⊆liftedStripUnion p b v w R (1/2)∧
      ∃t:ℝ,|t|<4/2 ∧ x=c+t•((1/2:ℝ)•(v i,w i)):=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩:=hi
  let c:LiftChart k:=(p i+q.1•b i+(3/4:ℝ)•v i,z+(3/4:ℝ)•w i)
  refine ⟨i,c,?_ ,2*(q.2-3/4),?_ ,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    have hT:(3/4:ℝ)+s/2∈Icc (1/2:ℝ) 1:=⟨by linarith [hs.1],by linarith [hs.2]⟩
    refine mem_iUnion.mpr ⟨i,⟨((q.1,3/4+s/2),z),⟨⟨hq.1,hT⟩,hz⟩,?_⟩⟩
    apply Prod.ext <;> dsimp [c] <;> simp only [Prod.smul_mk,smul_smul] <;>
      rw [add_smul] <;> ring_nf <;> abel
  · exact abs_lt.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · apply Prod.ext <;> dsimp [c] <;> simp only [Prod.smul_mk,smul_smul] <;> module

lemma exists_large_box_ratio (k:ℕ){C θ:ℝ}(hC:0 ≤ C)(hθ:0 < θ):
    ∃ R:ℝ,C < R ∧ 1-θ ≤ ((R-C)/(R+C))^k:=by
  have hInv:Tendsto (fun R:ℝ=>(R+C)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop C tendsto_id)
  have hLim:Tendsto (fun R:ℝ=>1-2*C*(R+C)⁻¹) atTop (𝓝 1):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hInv)
  have H:=hLim.pow k
  have hEv:∀ᶠ R:ℝ in atTop,1-θ< (1-2*C*(R+C)⁻¹)^k:=H.eventually (by simpa using eventually_gt_nhds (show 1-θ < 1 by linarith))
  obtain ⟨R,hR,h⟩:=((eventually_gt_atTop C).and hEv).exists
  refine ⟨R,hR,?_⟩
  have he:(R-C)/(R+C)=1-2*C*(R+C)⁻¹:=by field_simp [show R+C≠0 by linarith] <;> ring
  rw [he];exact h.le

/-- Actual planar input lifted through a genuine linear chart of the
ambient Euclidean space. The compensating box depends on the true
kernel velocities, not merely the projected directions. -/
theorem actual_planar_lift_chart {D k:ℕ}{I:Type*}[Fintype I][Nonempty I]
    (J:LiftChart k≃ₗ[ℝ]EVec D)(p b v:I→LiftPlane)(w:I→Fin k→ℝ)
    (hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (S:Set (EVec D))(hAxis:∀i,axisAllowed S (J (v i,w i)))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  classical
  let C:=∑ i,∑ j,|w i j|
  have hC:0 ≤ C:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>abs_nonneg _))
  have hW:∀i j,|w i j|≤C:=fun i j=>
    (Finset.single_le_sum (fun l _=>abs_nonneg (w i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _=>Finset.sum_nonneg (fun l _=>abs_nonneg (w r l))) (Finset.mem_univ i))
  obtain ⟨R,hR,hRratio⟩:=exists_large_box_ratio k hC (show 0 < γ/2 by positivity)
  let K:=planarStripUnion p b v 0
  let E:=planarStripUnion p b v (1/2)
  let G:=liftedStripUnion p b v w R 0
  let H:=liftedStripUnion p b v w R (1/2)
  have hG:=liftedStripUnion_compact p b v w R 0
  have hH:=liftedStripUnion_compact p b v w R (1/2)
  let μ:Measure (LiftChart k):=volume
  letI:μ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have hKp:0 < volume.real K:=planarStripUnion_positive p b v hTrans (by norm_num:0 < (1:ℝ))
  have hEp:0 < volume.real E:=planarStripUnion_positive p b v hTrans (by norm_num:(1/2:ℝ) < 1)
  have hGlo:volume.real K*(2*(R-C))^k ≤ μ.real G:=by
    have H0:=measureReal_mono (liftedStrip_lower p b v w hC (by norm_num:0 ≤ (0:ℝ)) hW)
      (hG.measure_lt_top (μ:=μ)).ne
    change μ.real (K×ˢkernelBox k (R-C)) ≤ μ.real G at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (sub_nonneg.mpr hR.le)] at H0
    exact H0
  have hHlo:volume.real E*(2*(R-C))^k ≤ μ.real H:=by
    have H0:=measureReal_mono (liftedStrip_lower p b v w hC (by norm_num:0 ≤ (1/2:ℝ)) hW)
      (hH.measure_lt_top (μ:=μ)).ne
    change μ.real (E×ˢkernelBox k (R-C)) ≤ μ.real H at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (sub_nonneg.mpr hR.le)] at H0
    exact H0
  have hHhi:μ.real H ≤ volume.real E*(2*(R+C))^k:=by
    have H0:=measureReal_mono (liftedStrip_upper p b v w (by norm_num:0 ≤ (1/2:ℝ)) hW)
      (((planarStripUnion_compact p b v (1/2)).prod (kernelBox_compact k (R+C))).measure_lt_top (μ:=μ)).ne
    change μ.real H ≤ μ.real (E×ˢkernelBox k (R+C)) at H0
    rw [show μ=(volume:Measure LiftPlane).prod (volume:Measure (Fin k→ℝ)) from rfl,measureReal_prod_prod,
      kernelBox_volume (by linarith)] at H0
    exact H0
  have hGp:0 < μ.real G:=(mul_pos hKp (pow_pos (by linarith) _)).trans_le hGlo
  have hHp:0 < μ.real H:=(mul_pos hEp (pow_pos (by linarith) _)).trans_le hHlo
  have hRatio:(1-γ/2)*(volume.real K/volume.real E) ≤ μ.real G/μ.real H:=by
    calc
      _ ≤ ((R-C)/(R+C))^k*(volume.real K/volume.real E):=mul_le_mul_of_nonneg_right hRratio (by positivity)
      _=(volume.real K*(2*(R-C))^k)/(volume.real E*(2*(R+C))^k):=by
        rw [div_pow,mul_pow,mul_pow]
        field_simp [show R+C≠0 by linarith,hEp.ne'] <;> ring
      _ ≤ μ.real G/(volume.real E*(2*(R+C))^k):=div_le_div_of_nonneg_right hGlo (mul_nonneg hEp.le (pow_nonneg (by linarith) _))
      _ ≤ _:=div_le_div_of_nonneg_left hGp.le hHp hHhi
  let u:I→LiftChart k:=fun i=>(1/2:ℝ)•(v i,w i)
  have hu:∀i,u i≠0:=by
    intro i hz
    have hv:v i≠0:=by
      intro h0
      have HH:((1:ℝ)•(0:LiftPlane)+(1:ℝ)•v i)=0:=by simp [h0]
      have H0:((0:ℝ)•b i+(1:ℝ)•v i)=0:=by simp [h0]
      exact one_ne_zero (((LinearIndependent.pair_iff).mp (hTrans i) 0 1 H0).2)
    have H:=congrArg Prod.fst hz
    change (1/2:ℝ)•v i=0 at H
    exact hv ((smul_eq_zero.mp H).resolve_left (by norm_num))
  obtain ⟨c,hc,T,hTn,hTa,hTp,hTgain⟩:=actual_compact_segment_transport μ volume J u hu hH hG hHp hGp
    (by norm_num:1 ≤ (4:ℝ)) hδ (show 0 < γ/2 by positivity) (by linarith:γ/2 < 1)
    (fun z hz=>actual_lift_segment_relation p b v w R z hz)
  refine ⟨T,hTn,?_ ,hTp,?_⟩
  · intro P hP
    obtain ⟨hAdm,i,hPax⟩:=hTa P hP
    obtain ⟨ω,hω,a,ha,hJ⟩:=hAxis i
    refine ⟨hAdm,ω,hω,c*(1/2)*a,mul_ne_zero (mul_ne_zero hc.ne' (by norm_num)) ha,?_⟩
    rw [hPax,show u i=(1/2:ℝ)•(v i,w i) from rfl,map_smul,hJ,smul_smul,smul_smul,mul_assoc]
  · have H:=mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 1-γ/2 by linarith)
    have hR0:1-γ ≤ (1-γ/2)*(1-γ/2):=by nlinarith
    calc
      _ ≤ ((1-γ/2)*(1-γ/2))*(volume.real K/volume.real E):=
        mul_le_mul_of_nonneg_right hR0 (by positivity)
      _=(1-γ/2)*((1-γ/2)*(volume.real K/volume.real E)):=by ring
      _ ≤ _:=H.trans hTgain

/-- Rank-two planar map split into its fixed right-inverse and kernel
coordinates. This is a genuine linear equivalence. -/
theorem actual_rank_two_chart {D:ℕ}(hD:2 ≤ D)(L:EVec D→ₗ[ℝ]LiftPlane)
    (hL:Function.Surjective L):
    ∃ J:LiftChart (D-2)≃ₗ[ℝ]EVec D,∀q,L (J q)=q.1:=by
  obtain ⟨R,hR⟩:=L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hRight:∀ x,L (R x)=x:=LinearMap.congr_fun hR
  have hKer:Module.finrank ℝ (LinearMap.ker L)=D-2:=by
    have H:=L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL,finrank_top,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at H
    omega
  let U:(Fin (D-2)→ℝ)≃ₗ[ℝ](LinearMap.ker L):=
    LinearEquiv.ofFinrankEq _ _ (by simp [hKer])
  let B:LiftChart (D-2)→ₗ[ℝ]EVec D:=
    { toFun:=fun q=>R q.1+(U q.2:EVec D)
      map_add':=fun x y=>by simp [map_add];abel
      map_smul':=fun a x=>by simp [smul_add] }
  have hB:∀q,L (B q)=q.1:=by
    intro q
    change L (R q.1+(U q.2:EVec D))=q.1
    rw [map_add,hRight,show L (U q.2:EVec D)=0 from (U q.2).property,add_zero]
  have hInj:Function.Injective B:=by
    intro q z h
    have h1:q.1=z.1:=by rw [←hB q,h, hB]
    have h2:(U q.2:EVec D)=(U z.2:EVec D):=by
      change R q.1+(U q.2:EVec D)=R z.1+(U z.2:EVec D) at h
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 (U.injective (Subtype.ext h2))
  have hSurj:Function.Surjective B:=by
    intro y
    have hY:y-R (L y)∈LinearMap.ker L:=by
      rw [LinearMap.mem_ker,map_sub,hRight,sub_self]
    refine ⟨(L y,U.symm ⟨y-R (L y),hY⟩),?_⟩
    change R (L y)+(U (U.symm ⟨y-R (L y),hY⟩):EVec D)=y
    rw [U.apply_symm_apply];simp <;> abel
  exact ⟨LinearEquiv.ofBijective B ⟨hInj,hSurj⟩,hB⟩

/-- Literal Appendix Proposition lift: finite actual planar segments,
actual rank-two projection and realized physical displacements. -/
theorem actual_planar_lift {D:ℕ}(hD:2 ≤ D){I:Type*}[Fintype I][Nonempty I]
    (L:EVec D→ₗ[ℝ]LiftPlane)(hL:Function.Surjective L)
    (p b v:I→LiftPlane)(hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (u:I→EVec D)(hu:∀i,L (u i)=v i)
    (S:Set (EVec D))(hAxis:∀i,axisAllowed S (u i))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  obtain ⟨J,hJ⟩:=actual_rank_two_chart hD L hL
  let w:I→Fin (D-2)→ℝ:=fun i=>(J.symm (u i)).2
  have hU:∀i,J (v i,w i)=u i:=by
    intro i
    have he:(J.symm (u i)).1=v i:=by rw [←hJ,J.apply_symm_apply,hu]
    have H:(v i,w i)=J.symm (u i):=Prod.ext he.symm rfl
    rw [H,J.apply_symm_apply]
  exact actual_planar_lift_chart J p b v w hTrans S (fun i=>by rw [hU];exact hAxis i) hδ hγ hγ1
end
end Directional
