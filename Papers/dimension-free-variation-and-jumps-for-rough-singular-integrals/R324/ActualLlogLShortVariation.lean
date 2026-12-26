import R324.ActualLlogLShortEnergy
import R324.ActualScaledRadialInterval
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Arbitrary pointwise finite disjoint real intervals within a true
dyadic shell. The kernel and shift are exactly the source planar
annular operator in Euclidean coordinates. -/
theorem actual_short_euclidean_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,1≤u i)(hV:∀i∈S,v i≤2)(hUV:∀i∈S,u i≤v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u i) (((2:ℝ)^j)*v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  let a:ℝ→ℂ:=fun t=>circularConvolution K (R*t) f x
  have hP:Measurable (fun t:ℝ=>(R*t,x)):=(measurable_const.mul measurable_id).prodMk measurable_const
  have ha:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp hP
  have h:=actual_short_radial_disjoint_sum ha S u v hU hV hUV hDis
  have he:∀i∈S,weightedRadialIntegral a (u i) (v i)=euclideanPlaneAnnulus K f (R*u i) (R*v i) x:=fun i hi=>
    weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) (by unfold R;positivity) (hUV i hi)
  have hE:∑i∈S,ENNReal.ofReal (‖weightedRadialIntegral a (u i) (v i)‖^2)=
      ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*u i) (R*v i) x‖^2):=
    Finset.sum_congr rfl (fun i hi=>by rw [he i hi])
  rw [hE] at h
  exact h

/-- All pointwise choices of finite short intervals can be arbitrary
functions of space. No data-dependent interval selection is frozen
before integration; nonnegative extended integrals preserve the bound. -/
theorem actual_LlogL_unit_short_disjoint_variation {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ){I:Type*}(T:Plane→ℤ→Finset I)(u v:Plane→ℤ→I→ℝ)
    (hU:∀x j i,i∈T x j→1≤u x j i)(hV:∀x j i,i∈T x j→v x j i≤2)
    (hUV:∀x j i,i∈T x j→u x j i≤v x j i)
    (hDis:∀x j,Set.PairwiseDisjoint (↑(T x j):Set I) (fun i=>Ioc (u x j i) (v x j i))):
    (∫⁻x,∑j∈S,∑i∈T x j,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u x j i) (((2:ℝ)^j)*v x j i) x‖^2))≤
      shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  refine (lintegral_mono fun x=>Finset.sum_le_sum (fun j _=>actual_short_euclidean_shell_bound hmK
    f.continuous.measurable j x (T x j) (u x j) (v x j) (hU x j) (hV x j) (hUV x j) (hDis x j))).trans ?_
  exact actual_LlogL_unit_short_energy hmK hZero hMod S f
end
end R324
