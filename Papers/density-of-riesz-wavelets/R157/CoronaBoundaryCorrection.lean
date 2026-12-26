import R157.CoronaBoundaryCoefficients
import R157.ActualVectorMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ENNReal lp InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
local instance coronaPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩

abbrev coronaHaar:=@AddCircle.haarAddCircle (2*Real.pi) coronaPeriodPos

structure CoronaBoundedBoundary where
  val:CoronaCircle→ℂ
  measurable:AEStronglyMeasurable val coronaHaar
  C:ℝ
  hC:0 ≤ C
  bound:∀ᵐz∂coronaHaar,‖val z‖ ≤ C

def coronaBoundaryCLM (b:CoronaBoundedBoundary):CoronaL2→L[ℂ]CoronaL2:=
  vectorMaskOp (fun z=>b.val z•ContinuousLinearMap.id ℂ ℂ)
    (b.measurable.smul aestronglyMeasurable_const) b.hC
    (b.bound.mono (fun z hz=>by simpa [norm_smul,ContinuousLinearMap.norm_id] using hz))

lemma coronaBoundaryCLM_ae (b:CoronaBoundedBoundary)(f:CoronaL2):
    coronaBoundaryCLM b f=ᵐ[coronaHaar] fun z=>b.val z*f z:=by
  unfold coronaBoundaryCLM
  filter_upwards [vectorMaskOp_ae (fun z=>b.val z•ContinuousLinearMap.id ℂ ℂ)
    (b.measurable.smul aestronglyMeasurable_const) b.hC
    (b.bound.mono (fun z hz=>by simpa [norm_smul,ContinuousLinearMap.norm_id] using hz)) f]
      with z hz
  simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul] using hz
lemma coronaBoundaryCLM_norm (b:CoronaBoundedBoundary)(f:CoronaL2):
    ‖coronaBoundaryCLM b f‖ ≤ b.C*‖f‖:=by
  refine (ContinuousLinearMap.le_opNorm (coronaBoundaryCLM b) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold coronaBoundaryCLM
  exact vectorMaskOp_norm _ _ _ _

/-- Normalized disk integral via the actual radial and angular measures.
The source smooth weight identities are proved for this integral. -/
def coronaDiskIntegral (F:ℂ→ℂ):ℂ:=
  ∫r in (0:ℝ)..1,(2*r:ℝ)•circleAverage F 0 r

lemma coronaDiskIntegral_integrable {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1)):
    IntervalIntegrable (fun r:ℝ=>(2*r:ℝ)•circleAverage F 0 r) volume 0 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  apply (continuous_const.mul continuous_id).continuousOn.smul
  apply ContinuousOn.circleAverage
  · apply hF.mono
    intro z hz
    exact mem_closedBall_zero_iff.mpr (by simpa [Set.mem_setOf_eq,sub_zero] using hz.2)
  · exact fun r hr=>hr.1

lemma coronaDiskIntegral_add {F G:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1)):
    coronaDiskIntegral (fun z=>F z+G z)=coronaDiskIntegral F+coronaDiskIntegral G:=by
  unfold coronaDiskIntegral
  rw [←intervalIntegral.integral_add (coronaDiskIntegral_integrable hF) (coronaDiskIntegral_integrable hG)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hr
  have hSub:sphere (0:ℂ) r⊆closedBall 0 1:=by
    intro z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    exact mem_closedBall_zero_iff.mpr (hZ.trans_le hr.2)
  change (2*r:ℝ)•circleAverage (fun z=>F z+G z) 0 r=(2*r:ℝ)•circleAverage F 0 r+(2*r:ℝ)•circleAverage G 0 r
  rw [circleAverage_fun_add ((hF.mono hSub).circleIntegrable hr.1)
    ((hG.mono hSub).circleIntegrable hr.1),smul_add]

lemma coronaDiskIntegral_sum {ι:Type*}[Fintype ι]{F:ι→ℂ→ℂ}
    (hF:∀i,ContinuousOn (F i) (closedBall 0 1)):
    coronaDiskIntegral (fun z=>∑ i,F i z)=∑ i,coronaDiskIntegral (F i):=by
  classical
  unfold coronaDiskIntegral
  rw [←intervalIntegral.integral_finsetSum (s:=Finset.univ)
    (fun i _=>coronaDiskIntegral_integrable (hF i))]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hr
  have hSub:sphere (0:ℂ) r⊆closedBall 0 1:=by
    intro z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    exact mem_closedBall_zero_iff.mpr (hZ.trans_le hr.2)
  change (2*r:ℝ)•circleAverage (fun z=>∑i,F i z) 0 r=∑i,(2*r:ℝ)•circleAverage (F i) 0 r
  rw [circleAverage_fun_sum (fun i _=>((hF i).mono hSub).circleIntegrable hr.1),Finset.smul_sum]

lemma coronaDiskIntegral_eq_zero {F:ℂ→ℂ}(hF:∀z∈closedBall (0:ℂ) 1,F z=0):
    coronaDiskIntegral F=0:=by
  unfold coronaDiskIntegral
  have H:(∫r in (0:ℝ)..1,(2*r:ℝ)•circleAverage F 0 r)=∫r in (0:ℝ)..1,(0:ℂ):=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)] at hr
    have hh:EqOn F (fun _=>0) (sphere 0 |r|):=by
      intro z hz
      apply hF z
      rw [mem_closedBall_zero_iff]
      have hZ:‖z‖=|r|:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
      rw [hZ,abs_of_nonneg hr.1]
      exact hr.2
    change (2*r:ℝ)•circleAverage F 0 r=0
    rw [circleAverage_congr_sphere hh,circleAverage_const,smul_zero]
  rw [H,intervalIntegral.integral_zero]

/-- Structural correction receiver. The hypotheses are the primitive
Stokes moments for the uncorrected product, prescribed actual negative
Fourier coefficients of each skew correction multiplied by f_j, and
the local Koszul differential cancellation. The conclusion is the
analyticity of the corrected vector, its genuine boundary identity
and a quantitative L² bound, not an assumed analytic right inverse. -/
theorem actual_corona_boundary_skew_receiver {n:ℕ}
    (f φ:Fin n→CoronaBoundedBoundary)(H:CoronaL2)
    (v:Fin n→Fin n→CoronaL2)(D:Fin n→ℂ→ℂ)(U:Fin n→Fin n→ℂ→ℂ)
    (hD:∀i,ContinuousOn (D i) (closedBall 0 1))
    (hU:∀i j,ContinuousOn (U i j) (closedBall 0 1))
    (hV:∀i j,v j i= -v i j)
    (hRow:∀ᵐt∂coronaHaar,∑i:Fin n,(f i).val t*(φ i).val t=1)
    (hKoszul:∀i z,z∈closedBall (0:ℂ) 1→D i z+∑j:Fin n,U i j z=0)
    (hStokes:∀(i:Fin n)(k:ℕ),
      fourierCoeff (coronaBoundaryCLM (φ i) H) (coronaNegativeIndex k)=
        coronaDiskIntegral (fun z=>D i z*z^k))
    (hMoment:∀(i j:Fin n)(k:ℕ),
      fourierCoeff (coronaBoundaryCLM (f j) (v i j)) (coronaNegativeIndex k)=
        coronaDiskIntegral (fun z=>U i j z*z^k)):
    ∃g:Fin n→CoronaL2,
      (∀i k,fourierCoeff (g i) (coronaNegativeIndex k)=0) ∧ 
      (∑i:Fin n,coronaBoundaryCLM (f i) (g i))=H  ∧ 
      ∀i,‖g i‖ ≤ (φ i).C*‖H‖+∑j:Fin n,(f j).C*‖v i j‖:=by
  classical
  let g:Fin n→CoronaL2:=fun i=>coronaBoundaryCLM (φ i) H+
    ∑j:Fin n,coronaBoundaryCLM (f j) (v i j)
  refine ⟨g,?_ ,?_ ,?_⟩
  · intro i k
    let m:=coronaNegativeIndex k
    have hIntegr:∀F:CoronaL2,Integrable F coronaHaar:=
      fun F=> (Lp.memLp F).integrable (by norm_num)
    have hFour: fourierCoeff (g i) m=
        fourierCoeff (coronaBoundaryCLM (φ i) H) m+
        ∑j:Fin n,fourierCoeff (coronaBoundaryCLM (f j) (v i j)) m:=by
      simp only [←fourierBasis_repr,g,map_add,map_sum,lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,Finset.sum_apply]
    rw [hFour]
    simp only [m,hStokes,hMoment]
    rw [←coronaDiskIntegral_sum (F:=fun j z=>U i j z*z^k) (fun j=>(hU i j).mul (by fun_prop))]
    rw [←coronaDiskIntegral_add (F:=fun z=>D i z*z^k) (G:=fun z=>∑j,U i j z*z^k)
      ((hD i).mul (by fun_prop)) (continuousOn_finsetSum _ (fun j _=>(hU i j).mul (by fun_prop)))]
    apply coronaDiskIntegral_eq_zero
    intro z hz
    rw [←Finset.sum_mul,←add_mul,hKoszul i z hz,zero_mul]
  · -- Exact a.e. product identity, followed by finite skew pair cancellation.
    apply Lp.ext
    have hG:∀i:Fin n,(g i:CoronaCircle→ℂ)=ᵐ[coronaHaar] fun t=>
        (φ i).val t*H t+∑j:Fin n,(f j).val t*(v i j) t:=by
      intro i
      unfold g
      have hAll:∀ᵐt∂coronaHaar,∀j:Fin n,
        (coronaBoundaryCLM (f j) (v i j)) t=(f j).val t*(v i j) t:=
        ae_all_iff.2 (fun j=>coronaBoundaryCLM_ae (f j) (v i j))
      filter_upwards [Lp.coeFn_add (coronaBoundaryCLM (φ i) H) (∑j:Fin n,coronaBoundaryCLM (f j) (v i j)),coronaBoundaryCLM_ae (φ i) H,
        Lp.coeFn_finsetSum Finset.univ (fun j=>coronaBoundaryCLM (f j) (v i j)),hAll] with t h1 h2 h3 h4
      have h2':(coronaBoundaryCLM (φ i) H) t=(φ i).val t*H t:=h2
      have h3':(∑j:Fin n,coronaBoundaryCLM (f j) (v i j)) t=∑j:Fin n,(coronaBoundaryCLM (f j) (v i j)) t:=by simpa only [Finset.sum_apply] using h3
      rw [h1]
      change (coronaBoundaryCLM (φ i) H) t+(∑j:Fin n,coronaBoundaryCLM (f j) (v i j)) t=_
      rw [h2',h3']
      rw [show ∑j:Fin n,(coronaBoundaryCLM (f j) (v i j)) t=
        ∑j:Fin n,(f j).val t*(v i j) t from Finset.sum_congr rfl (fun j _=>h4 j)]
    have hGAll:=ae_all_iff.2 hG
    have hFAll:=ae_all_iff.2 (fun i:Fin n=>coronaBoundaryCLM_ae (f i) (g i))
    have hSkew:∀ᵐt∂coronaHaar,∀i j:Fin n,(v j i) t= -(v i j) t:=
      ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>by
        rw [hV i j]
        filter_upwards [Lp.coeFn_neg (v i j)] with t ht
        exact ht))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i=>coronaBoundaryCLM (f i) (g i)),
      hGAll,hFAll,hRow,hSkew] with t ht hg hf hr hs
    rw [ht,Finset.sum_apply]
    simp_rw [hf,hg,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    have h1:(∑i:Fin n,(f i).val t*((φ i).val t*H t))=H t:=by
      simp_rw [←mul_assoc]
      rw [←Finset.sum_mul,hr,one_mul]
    have h2:(∑i:Fin n,∑j:Fin n,(f i).val t*((f j).val t*(v i j) t))=0:=by
      let B:=∑i:Fin n,∑j:Fin n,(f i).val t*((f j).val t*(v i j) t)
      have hB:B= -B:=by
        unfold B
        conv_lhs=>rw [Finset.sum_comm]
        simp_rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hs i j]
        ring
      change B=0
      have hh:B+B=0:=by
        calc
          B+B=(-B)+B:=congrArg (fun x:ℂ=>x+B) hB
          _=0:=neg_add_cancel B
      exact (mul_eq_zero.mp (show (2:ℂ)*B=0 by simpa [two_mul] using hh)).resolve_left (by norm_num)
    rw [h1,h2,add_zero]
  · intro i
    unfold g
    exact (norm_add_le _ _).trans (add_le_add (coronaBoundaryCLM_norm _ _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>coronaBoundaryCLM_norm _ _))))
end
end R157
