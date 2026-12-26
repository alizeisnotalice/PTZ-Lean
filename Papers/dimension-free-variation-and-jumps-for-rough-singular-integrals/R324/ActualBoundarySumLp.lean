import R324.ActualBoundaryComponentLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3700000
variable {N:ℕ}
def doubleLocalizedTail (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  doubleLocalizedTotal K (S.filter (fun j=>l≤j)) h f
def doubleLocalizedBoundary (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  doubleLocalizedTail K S h l f x-heatConvolution (heatScale (l-h)) (doubleLocalizedTotal K S h f) x
def boundaryOffsets (S:Finset ℤ)(l:Time N→ℤ):Finset ℤ:=
  (S.product (Finset.univ:Finset (Time N))).image (fun p=>p.1-l p.2)
lemma boundarySmallPair_zero (j l:ℤ)(x:Plane):boundarySmallPair j l (fun _=>0) x=0:=by
  unfold boundarySmallPair heatSmallPair heatPairDifference heatConvolution
  simp
lemma heatConvolution_finset_sum (t:ℝ≥0){I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i))(x:Plane):
    heatConvolution t (fun y=>∑i∈S,f i y) x=∑i∈S,heatConvolution t (f i) x:=by
  unfold heatConvolution
  apply integral_finset_sum
  intro i hi
  obtain ⟨hm,hin,M,hM,hB⟩:=hf i
  apply (integrable_const M).mono' (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun y=>hB _
lemma heatConvolution_const_mul (t:ℝ≥0)(c:ℂ)(f:Plane→ℂ)(x:Plane):
    heatConvolution t (fun y=>c*f y) x=c*heatConvolution t f x:=by unfold heatConvolution;rw [integral_const_mul]
lemma doubleLocalizedAnnulus_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (j h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedAnnulus K j h f):=
  (((hf.heatDifference _).const_mul_plane (4:ℂ)).sub_plane (hf.heatDifference _)).annulus hmK hK _
lemma doubleLocalizedTotal_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedTotal K S h f):=
  BoundedData.sum_plane _ _ fun j=>doubleLocalizedAnnulus_boundedData hmK hK j h hf
lemma doubleLocalizedBoundary_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedBoundary K S h l f):=
  (doubleLocalizedTotal_boundedData hmK hK _ _ hf).sub_plane ((doubleLocalizedTotal_boundedData hmK hK _ _ hf).heat _)
lemma singleDoubleLocalizedAnnulus_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedAnnulus K j h f x=∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*
      heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
  simpa [doubleLocalizedTotal,doubleTotalSingle] using actual_doubleLocalizedTotal_eq hmK hK {j} h hf x

theorem actual_doubleLocalizedBoundary_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N)(x:Plane):
    doubleLocalizedBoundary K S h (l i) f x=
      ∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*∑k∈boundaryOffsets S l,boundaryComponent K S l h k c f i x:=by
  unfold doubleLocalizedBoundary doubleLocalizedTail doubleLocalizedTotal
  rw [heatConvolution_finset_sum _ S _ (fun j=>doubleLocalizedAnnulus_boundedData hmK hK j h hf)]
  rw [Finset.sum_filter,←Finset.sum_sub_distrib]
  have he:∀j:ℤ,(if l i≤j then doubleLocalizedAnnulus K j h f x else 0)-
    heatConvolution (heatScale (l i-h)) (doubleLocalizedAnnulus K j h f) x=
      ∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*boundarySmallPair (j-h) (l i-h)
        (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
    intro j
    let G:=fun c:ℕ=>heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f))
    have hG:∀c,BoundedData volume (fun y=>(doubleHeatCoeff c:ℂ)*G c y):=
      fun c=>(((hf.heatSmallPair c (j-h)).annulus hmK hK _).heatSmallPair 0 _).const_mul_plane _
    have hEq:doubleLocalizedAnnulus K j h f=(fun y=>∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*G c y):=
      funext (singleDoubleLocalizedAnnulus_eq hmK hK j h hf)
    rw [hEq,heatConvolution_finset_sum _ _ _ hG]
    simp_rw [heatConvolution_const_mul]
    unfold boundarySmallPair
    by_cases hh:l i≤j
    · simp only [hh,if_true,show l i-h≤j-h by omega]
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      unfold G
      ring
    · simp only [hh,if_false,show ¬l i-h≤j-h by omega,zero_sub]
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      unfold G
      ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←Finset.mul_sum]
  congr 1
  let T:=S.image (fun j=>j-l i)
  have hT:T⊆boundaryOffsets S l:=by
    intro k hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩
  have hEq:∑k∈T,boundaryComponent K S l h k c f i x=
      ∑j∈S,boundarySmallPair (j-h) (l i-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
    unfold T
    rw [Finset.sum_image (fun j _ j' _ h=>sub_left_injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    unfold boundaryComponent boundaryInput
    rw [show l i+(j-l i)=j by ring,if_pos hj]
  rw [←hEq]
  apply Finset.sum_subset hT
  intro k hk hnt
  have hn:¬l i+k∈S:=by
    intro hmem
    exact hnt (Finset.mem_image.mpr ⟨l i+k,hmem,by ring⟩)
  unfold boundaryComponent boundaryInput
  rw [if_neg hn]
  exact boundarySmallPair_zero _ _ _

lemma boundaryGeom_sum (S:Finset ℤ):∑k∈S,boundaryGeom k≤4:=by
  have hPt:∀k:ℤ,boundaryGeom k≤1*halfGeom^(dyadicDistance k 0):=by
    intro k
    unfold boundaryGeom dyadicDistance halfGeom
    rw [sub_zero,zpow_neg,zpow_natCast,←inv_pow,ENNReal.ofReal_pow (by norm_num:0≤(4:ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ)),ENNReal.ofReal_ofNat,one_mul]
    exact pow_le_pow_left' (by norm_num:(4:ℝ≥0∞)⁻¹≤2⁻¹) _
  exact (centered_geometric_sum _ 1 0 S hPt).trans_eq (by norm_num)

def doubleBoundaryNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (∑c∈Finset.range 29,(doubleHeatCoeff c:ℝ≥0∞))*4*boundaryComponentNormC K p
theorem actual_doubleLocalizedBoundary_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    vectorLpNorm p (fun i=>doubleLocalizedBoundary K S h (l i) f)≤
      doubleBoundaryNormC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let T:=boundaryOffsets S l
  let G:=fun c k=>boundaryComponent K S l h k c f
  let F:=fun c i x=>∑k∈T,G c k i x
  have hmG:∀c k i,Measurable (G c k i):=fun c k i=>(boundaryComponent_boundedData hmK hK S l h k c hf i).1
  have hmF:∀c i,Measurable (F c i):=fun c i=>Finset.measurable_sum _ (fun k _=>hmG c k i)
  have hEq:(fun i=>doubleLocalizedBoundary K S h (l i) f)=(fun i x=>∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*F c i x):=by
    funext i x
    exact actual_doubleLocalizedBoundary_eq hmK hK S l h hf i x
  rw [hEq]
  refine (vectorLpNorm_finset_triangle hp.le (Finset.range 29) _ (fun c i=>measurable_const.mul (hmF c i))).trans ?_
  simp_rw [vectorLpNorm_smul hp.le (F _) (hmF _)]
  let C:=boundaryComponentNormC K p
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  have hF:∀c,vectorLpNorm p (F c)≤4*C*J:=by
    intro c
    refine (vectorLpNorm_finset_triangle hp.le T (G c) (hmG c)).trans ?_
    have h:=Finset.sum_le_sum (s:=T) (fun k _=>actual_boundaryComponent_Lp hmK hK S l hl h k c hf hp)
    rw [←Finset.sum_mul,←Finset.mul_sum] at h
    refine h.trans ?_
    unfold C J
    exact (mul_le_mul_right' (mul_le_mul_left' (boundaryGeom_sum T) _) _).trans_eq (by ring)
  have hh:=Finset.sum_le_sum (s:=Finset.range 29) (fun c _=>mul_le_mul_left' (hF c) (ENNReal.ofReal ‖(doubleHeatCoeff c:ℂ)‖))
  refine hh.trans_eq ?_
  rw [←Finset.sum_mul]
  have he':(∑c∈Finset.range 29,ENNReal.ofReal ‖(doubleHeatCoeff c:ℂ)‖)=∑c∈Finset.range 29,(doubleHeatCoeff c:ℝ≥0∞):=by
    apply Finset.sum_congr rfl
    intro c hc
    norm_num
  rw [he']
  unfold doubleBoundaryNormC C J
  ring
end
end R324
