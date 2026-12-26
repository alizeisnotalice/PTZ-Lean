import R324.ActualHeatAnnulusCommute
import R324.ActualHeatDoubleFactor
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def doubleLocalizedAnnulus (K:Circle→ℂ)(j h:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  actualAnnulusAt K ((2:ℝ)^j) (heatDoubleFactor (j-h) f)
def doubleLocalizedTotal (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,doubleLocalizedAnnulus K j h f x
def doubleTotalSingle (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(k:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)) x
lemma actual_annulus_input_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){I:Type*}(T:Finset I)(g:I→Plane→ℂ)(hg:∀i,BoundedData volume (g i))(x:Plane):
    actualAnnulusAt K R (fun y=>∑i∈T,g i y) x=∑i∈T,actualAnnulusAt K R (g i) x:=by
  unfold actualAnnulusAt shiftConvolution
  simp_rw [Finset.mul_sum]
  apply integral_finset_sum
  intro i hi
  obtain ⟨hm,hin,M,hM,hB⟩:=hg i
  have hW:=annulusWeight_integrable hmK hK
  simpa only [mul_comm] using hW.bdd_mul (hm.comp (measurable_const.sub (annulusShift_measurable R))).aestronglyMeasurable ⟨M,fun z=>hB _⟩
lemma BoundedData.const_mul_plane {f:Plane→ℂ}(hf:BoundedData volume f)(c:ℂ):BoundedData volume (fun x=>c*f x):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨measurable_const.mul hm,hi.const_mul c,‖c‖*M,by positivity,fun x=>?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
lemma actual_annulus_input_const_mul (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(c:ℂ)(x:Plane):
    actualAnnulusAt K R (fun y=>c*f y) x=c*actualAnnulusAt K R f x:=by
  unfold actualAnnulusAt shiftConvolution
  simp_rw [show ∀a b:ℂ,a*(c*b)=c*(a*b) by intro a b;ring,integral_const_mul]
lemma BoundedData.heatSmallPair {f:Plane→ℂ}(hf:BoundedData volume f)(k:ℕ)(j:ℤ):
    BoundedData volume (heatSmallPair k j f):=hf.heatPair _ _ _
lemma actual_doubleLocalizedTotal_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedTotal K S h f x=∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*doubleTotalSingle K S h k f x:=by
  unfold doubleLocalizedTotal doubleLocalizedAnnulus doubleTotalSingle
  simp_rw [show ∀j:ℤ,heatDoubleFactor (j-h) f=(fun y=>∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f) y)
      from fun j=>funext (actual_heatDoubleFactor_identity (j-h) hf)]
  have hB:∀j:ℤ,∀k:ℕ,BoundedData volume (fun y=>(doubleHeatCoeff k:ℂ)*heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f) y):=
    fun j k=>((hf.heatSmallPair k (j-h)).heatSmallPair 0 (j-h)).const_mul_plane _
  have hComm:∀j:ℤ,∀k:ℕ,actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f)) x=
      heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)) x:=
    fun j k=>(heatPair_annulus_commute hmK hK _ _ _ _ (hf.heatSmallPair k _) x).symm
  simp_rw [actual_annulus_input_sum hmK hK _ _ _ (hB _),actual_annulus_input_const_mul,hComm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]

theorem actual_doubleTotalSingle_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ)(k:ℕ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖doubleTotalSingle K S h k f x‖^p))≤
      (heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let g:=fun j:ℤ=>actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)
  let T:=S.image (fun j=>j-h)
  let G:=fun l:ℤ=>g (l+h)
  have hg:∀j,BoundedData volume (g j):=fun j=>(hf.heatSmallPair k _).annulus hmK hK _
  have hS:=actual_heatPair_synthesis_Lp ((1:ℕ)/2:ℝ≥0) ((2:ℕ)/2:ℝ≥0)
    (by apply NNReal.coe_le_coe.mp; norm_num) (by apply NNReal.coe_le_coe.mp; norm_num) T G (fun l=>hg (l+h)) hp -- inequalities fixed below
  have hT:∀F:ℤ→ℝ≥0∞,(∑l∈T,F (l+h))=∑j∈S,F j:=by
    intro F
    unfold T
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    apply Finset.sum_congr rfl (fun j _=>by rw [sub_add_cancel])
  have hEq:∀x,doubleTotalSingle K S h k f x=∑l∈T,heatPairDifference ((1:ℕ)/2:ℝ≥0) ((2:ℕ)/2:ℝ≥0) l (G l) x:=by
    intro x
    unfold doubleTotalSingle T G g heatSmallPair
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    simp only [sub_add_cancel]
  simp_rw [←hEq,show ∀x,(∑l∈T,ENNReal.ofReal (‖G l x‖^2))=∑j∈S,ENNReal.ofReal (‖g j x‖^2) from fun x=>hT (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))] at hS
  refine hS.trans ?_
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let a:=fun j:↥S=>heatSmallPair k (j.val-h) f
  have hmg:∀j:↥S,Measurable (a j):=fun j=>(show BoundedData volume f from ⟨hmf,hif,M,hM,hB⟩).heatSmallPair k _ |>.1
  have ha:∀j:↥S,∀x,‖a j x‖≤2*M:=fun j x=>(norm_sub_le _ _).trans (by
    have h1:=heatConvolution_bound (((k+1:ℕ)/2:ℝ≥0)*heatScale (j.val-h)) hmf hB x
    have h2:=heatConvolution_bound (((k+2:ℕ)/2:ℝ≥0)*heatScale (j.val-h)) hmf hB x
    linarith)
  have hV:=actual_annular_vector_Lp hmK hK (fun j:↥S=>(2:ℝ)^j.val) (fun j=>by positivity) a hmg ha hp
  have he1:∀x,vectorSq (fun j:↥S=>actualAnnulusAt K ((2:ℝ)^j.val) (a j)) x=∑j∈S,ENNReal.ofReal (‖g j x‖^2):=
    fun x=>Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))
  have he2:∀x,vectorSq a x=∑l∈T,ENNReal.ofReal (‖heatSmallPair k l f x‖^2):=by
    intro x
    unfold vectorSq a T
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    exact Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖heatSmallPair k (j-h) f x‖^2))
  simp_rw [he1,he2] at hV
  have hU:((k+1:ℕ)/2:ℝ≥0)≤((k+2:ℕ)/2:ℝ≥0):=by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show k+1≤k+2 by omega)) (by norm_num)
  have hUV:((k+2:ℕ)/2:ℝ≥0)≤4*((k+1:ℕ)/2:ℝ≥0):=by
    apply NNReal.coe_le_coe.mp
    push_cast
    have hk:0≤(k:ℝ):=by positivity
    linarith
  have hQ:=actual_heatPairDifference_square_Lp _ _ hU hUV T hmf hif hB hp
  have hB':(∫⁻x,(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(p/2))≤positiveAnnularVectorC K p*heatSqC p*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=hV.trans ((mul_le_mul_left' hQ _).trans_eq (by unfold heatSqC;ring))
  exact (mul_le_mul_left' hB' _).trans_eq (by ring)
end
end R324
