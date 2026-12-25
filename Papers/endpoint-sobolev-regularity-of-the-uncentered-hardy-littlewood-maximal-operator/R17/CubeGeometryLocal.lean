import R136.ActualBoxBV
import R136.BVLocalTranslation
import R17.PathNeighborhoodTransfer
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

def openCube (c:X d)(r:ℝ):Set (X d):={x|∀ i,|x i-c i|<r}
def closedCube (c:X d)(r:ℝ):Set (X d):={x|∀ i,|x i-c i|≤r}

lemma openCube_eq_box (c:X d)(r:ℝ):
    openCube c r=bvBox (fun i=>c i-r) (fun i=>c i+r):=by
  ext x
  constructor <;> intro h i
  · change c i-r<x i ∧ x i<c i+r
    have H:=abs_lt.mp (h i)
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  · obtain ⟨h1,h2⟩:=h i
    change c i-r<x i at h1
    change x i<c i+r at h2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma openCube_isOpen (c:X d)(r:ℝ):IsOpen (openCube c r):=by
  have H:openCube c r=⋂i:Fin d,{x:X d| |x i-c i|<r}:=by ext x;simp [openCube]
  rw [H]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt ((((EuclideanSpace.proj i).continuous).sub continuous_const).abs) continuous_const

lemma openCube_measurable (c:X d)(r:ℝ):MeasurableSet (openCube c r):=(openCube_isOpen c r).measurableSet
lemma closedCube_isClosed (c:X d)(r:ℝ):IsClosed (closedCube c r):=by
  have H:closedCube c r=⋂i:Fin d,{x:X d| |x i-c i|≤r}:=by ext x;simp [closedCube]
  rw [H]
  exact isClosed_iInter fun i=>isClosed_le ((((EuclideanSpace.proj i).continuous).sub continuous_const).abs) continuous_const

lemma openCube_volume (c:X d)(r:ℝ):volume (openCube c r)=(ENNReal.ofReal (2*r))^d:=by
  rw [openCube_eq_box,bvBox_volume]
  simp only [show ∀i:Fin d,c i+r-(c i-r)=2*r by intro i;ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
lemma openCube_volume_pos (c:X d){r:ℝ}(hr:0<r):0<volume (openCube c r):=by rw [openCube_volume];positivity
lemma openCube_volume_lt_top (c:X d)(r:ℝ):volume (openCube c r)<⊤:=by
  rw [openCube_volume]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
lemma closedCube_subset_openCube (c:X d){r R:ℝ}(h:r<R):closedCube c r⊆openCube c R:=
  fun _ hx i=>(hx i).trans_lt h
lemma openCube_subset_closedCube (c:X d)(r:ℝ):openCube c r⊆closedCube c r:=fun _ hx i=>(hx i).le
lemma closedCube_isCompact (c:X d){r:ℝ}(hr:0≤r):IsCompact (closedCube c r):=by
  let R:ℝ:=(d:ℝ)*r+‖c‖
  have hbound:closedCube c r⊆closedBall (0:X d) R:=by
    intro x hx
    have H:‖x-c‖≤(d:ℝ)*r:=by
      refine (euclidean_norm_le_coord_sum _).trans ?_
      simp only [PiLp.sub_apply]
      exact (Finset.sum_le_sum fun i _=>hx i).trans_eq (by simp)
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖x‖=‖(x-c)+c‖:=by rw [sub_add_cancel]
      _≤‖x-c‖+‖c‖:=norm_add_le _ _
      _≤R:=add_le_add_right H _
  exact (isCompact_closedBall _ _).of_isClosed_subset (closedCube_isClosed c r) hbound

lemma openCube_convex (c:X d)(r:ℝ):Convex ℝ (openCube c r):=by
  intro x hx y hy a b ha hb hab i
  have H:((a • x+b • y) i-c i)=a*(x i-c i)+b*(y i-c i):=by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    calc
      _=a*x i+b*y i-(a+b)*c i:=by rw [hab,one_mul]
      _=_:=by ring
  change |(a • x+b • y) i-c i|<r
  rw [H]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  have h1:=hx i
  have h2:=hy i
  by_cases hpa:a=0
  · simp only [hpa,zero_add] at hab
    simpa [hpa,hab] using h2
  · have ha':0<a:=lt_of_le_of_ne ha (Ne.symm hpa)
    have H1:=mul_lt_mul_of_pos_left h1 ha'
    have H2:=mul_le_mul_of_nonneg_left h2.le hb
    calc
      _<a*r+b*r:=add_lt_add_of_lt_of_le H1 H2
      _=(a+b)*r:=by ring
      _=r:=by rw [hab,one_mul]

lemma cube_add_ball_buffer {c x y:X d}{r s R:ℝ}(hx:x∈openCube c r)(hy:‖y-x‖<s)(h:r+s≤R):
    y∈openCube c R:=by
  intro i
  have H:|y i-x i|≤‖y-x‖:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  calc
    |y i-c i|=|(y i-x i)+(x i-c i)|:=by ring_nf
    _≤|y i-x i|+|x i-c i|:=abs_add_le _ _
    _<s+r:=add_lt_add (H.trans_lt hy) (hx i)
    _≤R:=by linarith

lemma cube_diff_ball {c x y:X d}{r:ℝ}(hr:0<r)(hx:x∈openCube c r)(hy:y∈openCube c r):
    ‖y-x‖≤(d:ℝ)*(2*r):=by
  refine (euclidean_norm_le_coord_sum _).trans ?_
  simp only [PiLp.sub_apply]
  have H(i:Fin d):|y i-x i|≤2*r:=by
    have HH:=abs_sub (y i-c i) (x i-c i)
    rw [sub_sub_sub_cancel_right] at HH
    linarith [hx i,hy i]
  exact (Finset.sum_le_sum fun i _=>H i).trans_eq (by simp)

end
end R17
