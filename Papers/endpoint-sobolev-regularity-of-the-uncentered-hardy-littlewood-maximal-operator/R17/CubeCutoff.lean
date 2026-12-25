import R17.CubePoincare
import R136.SmoothAnnularCutoff
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

def cubeCutoffLine (i:Fin d):X d→L[ℝ]X 1:=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single 0 (1:ℝ))
def cubeCutoffFactor (c:X d)(r:ℝ)(i:Fin d)(x:X d):ℝ:=
  annularCutoff (0:X 1) (2*r) (r/2) (cubeCutoffLine i (x-c))
def cubeCutoff (c:X d)(r:ℝ)(x:X d):ℝ:=∏i:Fin d,cubeCutoffFactor c r i x

lemma cubeCutoffLine_norm {i:Fin d}(x:X d):‖cubeCutoffLine i x‖=|x i|:=by
  simp [cubeCutoffLine,ContinuousLinearMap.smulRight_apply,norm_smul,EuclideanSpace.norm_single,Real.norm_eq_abs]

lemma cubeCutoffFactor_range (c:X d)(r:ℝ)(i:Fin d)(x:X d):
    0≤cubeCutoffFactor c r i x∧cubeCutoffFactor c r i x≤1:=annularCutoff_range _ _ _ _

lemma cubeCutoffFactor_smooth (c:X d)(r:ℝ)(i:Fin d):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (cubeCutoffFactor c r i):=
  (annularCutoff_smooth (0:X 1) (2*r) (r/2)).comp ((cubeCutoffLine i).contDiff.comp (contDiff_id.sub contDiff_const))

lemma cubeCutoff_smooth (c:X d)(r:ℝ):ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (cubeCutoff c r):=by
  change ContDiff ℝ _ (fun x=>∏i∈(Finset.univ:Finset (Fin d)),cubeCutoffFactor c r i x)
  apply contDiff_prod
  exact fun i _=>cubeCutoffFactor_smooth c r i

lemma cubeCutoff_range (c:X d)(r:ℝ)(x:X d):0≤cubeCutoff c r x∧cubeCutoff c r x≤1:=by
  exact ⟨Finset.prod_nonneg (fun i _=>(cubeCutoffFactor_range c r i x).1),
    Finset.prod_le_one (fun i _=>(cubeCutoffFactor_range c r i x).1) (fun i _=>(cubeCutoffFactor_range c r i x).2)⟩

lemma cubeCutoff_one (c:X d){r:ℝ}(hr:0<r){x:X d}(hx:x∈closedCube c (2*r)):
    cubeCutoff c r x=1:=by
  unfold cubeCutoff
  apply Finset.prod_eq_one
  intro i _
  apply annularCutoff_one (0:X 1) (by positivity) (by positivity)
  rw [mem_closedBall,dist_zero_right,cubeCutoffLine_norm,PiLp.sub_apply]
  exact hx i

lemma cubeCutoff_zero (c:X d){r:ℝ}(hr:0<r){x:X d}(hx:x∉openCube c ((5/2)*r)):cubeCutoff c r x=0:=by
  have H:∃i:Fin d,((5/2)*r)≤|x i-c i|:=by
    by_contra h
    push_neg at h
    exact hx h
  obtain ⟨i,hi⟩:=H
  unfold cubeCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply annularCutoff_zero (0:X 1) (by positivity) (by positivity)
  rw [mem_ball,dist_zero_right,cubeCutoffLine_norm,PiLp.sub_apply,not_lt]
  linarith

lemma cubeCutoff_support (c:X d){r:ℝ}(hr:0<r):
    tsupport (cubeCutoff c r)⊆closedCube c ((5/2)*r):=by
  apply closure_minimal _ (closedCube_isClosed _ _)
  intro x hx
  apply openCube_subset_closedCube
  by_contra h
  exact hx (cubeCutoff_zero c hr h)

lemma cubeCutoff_compact (c:X d){r:ℝ}(hr:0<r):HasCompactSupport (cubeCutoff c r):=
  (closedCube_isCompact c (by positivity:0≤(5/2)*r)).of_isClosed_subset isClosed_closure (cubeCutoff_support c hr)

lemma cubeCutoff_deriv_zero_outside (c:X d){r:ℝ}(hr:0<r){x:X d}
    (hx:x∉closedCube c ((5/2)*r)):fderiv ℝ (cubeCutoff c r) x=0:=by
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
  filter_upwards [(closedCube_isClosed c ((5/2)*r)).isOpen_compl.mem_nhds hx] with y hy
  exact cubeCutoff_zero c hr (fun H=>hy (openCube_subset_closedCube _ _ H))

lemma cubeCutoffFactor_deriv_bound (c:X d){r:ℝ}(hr:0<r)(i:Fin d)(x v:X d):
    |fderiv ℝ (cubeCutoffFactor c r i) x v|≤(2*annularCutoffC/r)*‖v‖:=by
  let L:=cubeCutoffLine i
  have H:(fun y:X d=>L (y-c))=fun y=>L y-L c:=by funext y;rw [map_sub]
  have hDiff:HasFDerivAt (fun y:X d=>L (y-c)) L x:=by
    rw [H]
    simpa using L.hasFDerivAt.sub_const (L c)
  have hF:HasFDerivAt (cubeCutoffFactor c r i)
      ((fderiv ℝ (annularCutoff (0:X 1) (2*r) (r/2)) (L (x-c))).comp L) x:=
    (((annularCutoff_smooth (0:X 1) (2*r) (r/2)).differentiable (by norm_num) _).hasFDerivAt.comp x hDiff)
  rw [hF.fderiv,ContinuousLinearMap.comp_apply]
  have h:=annularCutoff_deriv_bound (0:X 1) (by positivity:0<2*r) (by positivity:0<r/2) (L (x-c)) (L v)
  rw [show annularCutoffC/(r/2)=2*annularCutoffC/r by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by have:=annularCutoffC_pos;positivity))
  rw [cubeCutoffLine_norm]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma cubeCutoff_deriv_bound (c:X d){r:ℝ}(hr:0<r)(x v:X d):
    |fderiv ℝ (cubeCutoff c r) x v|≤(2*(d:ℝ)*annularCutoffC/r)*‖v‖:=by
  have hC:=annularCutoffC_pos
  change |fderiv ℝ (∏ i ∈ (Finset.univ:Finset (Fin d)),cubeCutoffFactor c r i ·) x v|≤_
  rw [fderiv_finset_prod (fun i _=>(cubeCutoffFactor_smooth c r i).differentiable (by norm_num) x)]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑i:Fin d,(2*annularCutoffC/r)*‖v‖:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg fun j _=>(cubeCutoffFactor_range c r j x).1)]
      refine (mul_le_mul_of_nonneg_right
        (Finset.prod_le_one (fun j _=>(cubeCutoffFactor_range c r j x).1)
          (fun j _=>(cubeCutoffFactor_range c r j x).2))
        (abs_nonneg _)).trans ?_
      simpa only [one_mul] using cubeCutoffFactor_deriv_bound c hr i x v
    _=_:=by simp;ring
end
end R17
