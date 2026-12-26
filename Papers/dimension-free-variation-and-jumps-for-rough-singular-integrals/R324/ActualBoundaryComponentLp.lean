import R324.ActualBoundarySmallVectorLp
import R324.ActualDoubleTotalUniformLp
import R324.ActualComplexVectorMinkowski
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma BoundedData.zero_plane:BoundedData volume (fun _:Plane=>(0:ℂ)):=⟨measurable_const,integrable_zero _ _ _,0,le_rfl,by simp⟩
def boundaryInput (K:Circle→ℂ)(S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ)(f:Plane→ℂ)(i:Time N):Plane→ℂ:=
  if l i+k∈S then actualAnnulusAt K ((2:ℝ)^(l i+k)) (heatSmallPair c (l i+k-h) f) else fun _=>0
def boundaryComponent (K:Circle→ℂ)(S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ)(f:Plane→ℂ)(i:Time N):Plane→ℂ:=
  boundarySmallPair (l i+k-h) (l i-h) (boundaryInput K S l h k c f i)
lemma BoundedData.boundarySmallPair {f:Plane→ℂ}(hf:BoundedData volume f)(j l:ℤ):
    BoundedData volume (boundarySmallPair j l f):=by
  unfold R324.boundarySmallPair
  by_cases hl:l≤j
  · simp only [hl,if_true]
    exact (hf.heatSmallPair 0 j).sub_plane ((hf.heatSmallPair 0 j).heat (heatScale l))
  · simp only [hl,if_false]
    exact BoundedData.zero_plane.sub_plane ((hf.heatSmallPair 0 j).heat (heatScale l))
lemma boundaryInput_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N):
    BoundedData volume (boundaryInput K S l h k c f i):=by
  unfold boundaryInput
  split_ifs
  · exact (hf.heatSmallPair c _).annulus hmK hK _
  · exact BoundedData.zero_plane
lemma boundaryComponent_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N):
    BoundedData volume (boundaryComponent K S l h k c f i):=
  (boundaryInput_boundedData hmK hK S l h k c hf i).boundarySmallPair _ _
def boundaryComponentNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (boundarySmallVectorC p)^(1/p)*(positiveAnnularVectorC K p*heatSqC p)^(1/p)

theorem actual_boundaryComponent_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    vectorLpNorm p (boundaryComponent K S l h k c f)≤
      boundaryComponentNormC K p*boundaryGeom k*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let a:=fun i:Time N=>if l i+k∈S then heatSmallPair c (l i+k-h) f else fun _=>0
  let g:=boundaryInput K S l h k c f
  have hg:∀i,BoundedData volume (g i):=fun i=>boundaryInput_boundedData hmK hK S l h k c hf i
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hBa:∀i x,‖a i x‖≤2*M:=by
    intro i x
    unfold a
    split_ifs
    · exact (norm_sub_le _ _).trans (by
        have h1:=heatConvolution_bound (((c+1:ℕ)/2:ℝ≥0)*heatScale (l i+k-h)) hmf hB x
        have h2:=heatConvolution_bound (((c+2:ℕ)/2:ℝ≥0)*heatScale (l i+k-h)) hmf hB x
        linarith)
    · simp;positivity
  have hma:∀i,Measurable (a i):=by
    intro i
    unfold a
    split_ifs
    · exact (show BoundedData volume f from ⟨hmf,hif,M,hM,hB⟩).heatSmallPair _ _ |>.1
    · exact measurable_const
  have he:∀i,actualAnnulusAt K ((2:ℝ)^(l i+k)) (a i)=g i:=by
    intro i
    unfold a g boundaryInput
    split_ifs
    · rfl
    · funext x; simp [actualAnnulusAt,shiftConvolution]
  have hBg:∀i x,‖g i x‖≤2*M*(∫z,‖annulusWeight K z‖ ∂annulusParamMeasure):=by
    intro i x
    rw [←he]
    exact shiftConvolution_bound _ _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) (hma i) (hBa i) x
  have hV:=actual_annular_vector_Lp hmK hK (fun i:Time N=>(2:ℝ)^(l i+k)) (fun i=>by positivity) a hma hBa hp
  simp_rw [he] at hV
  let T:=S.image (fun j=>j-h)
  have hSq:∀x,vectorSq a x≤∑j∈T,ENNReal.ofReal (‖heatSmallPair c j f x‖^2):=by
    intro x
    let U:=Finset.univ.filter (fun i:Time N=>l i+k∈S)
    let F:=fun j:ℤ=>ENNReal.ofReal (‖heatSmallPair c j f x‖^2)
    have hEq:vectorSq a x=∑i∈U,F (l i+k-h):=by
      unfold vectorSq U
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      unfold a F
      split_ifs <;> simp
    rw [hEq,←Finset.sum_image (f:=F) (fun i _ j _ hej=>hl.injective (by omega : l i=l j))]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>bot_le)
    intro z hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨l i+k,(Finset.mem_filter.mp hi).2,rfl⟩
  have hU:((c+1:ℕ)/2:ℝ≥0)≤((c+2:ℕ)/2:ℝ≥0):=by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show c+1≤c+2 by omega)) (by norm_num)
  have hUV:((c+2:ℕ)/2:ℝ≥0)≤4*((c+1:ℕ)/2:ℝ≥0):=by
    apply NNReal.coe_le_coe.mp
    push_cast
    have hC:0≤(c:ℝ):=by positivity
    linarith
  have hQ:=actual_heatPairDifference_square_Lp _ _ hU hUV T hmf hif hB hp
  have hIn:(∫⁻x,(vectorSq g x)^(p/2))≤positiveAnnularVectorC K p*heatSqC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    refine hV.trans ?_
    have hh:=(lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSq x) (by positivity:p/2≥0))).trans hQ
    exact (mul_le_mul_left' hh _).trans_eq (by unfold heatSqC;ring)
  let b:=fun i:Time N=>l i-h
  have hb:Monotone b:=fun i j hij=>sub_le_sub_right (hl.monotone hij) h
  have hP:=actual_boundarySmallPair_vector_Lp b hb k g hg hBg hp
  have hbEq:∀i x,boundarySmallPair (b i+k) (b i) (g i) x=boundaryComponent K S l h k c f i x:=by
    intro i x
    unfold b g boundaryComponent
    rw [show l i-h+k=l i+k-h by ring]
  have heQ:(fun i=>boundarySmallPair (b i+k) (b i) (g i))=boundaryComponent K S l h k c f:=funext (fun i=>funext (hbEq i))
  rw [heQ] at hP
  have hFull:=hP.trans (mul_le_mul_left' hIn _)
  unfold vectorLpNorm boundaryComponentNormC
  refine (ENNReal.rpow_le_rpow hFull (by positivity:0≤1/p)).trans_eq ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p)]
  rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  ring
end
end R324
