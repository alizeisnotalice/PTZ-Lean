import R363.ActualMixAlgebra
import R363.ActualPhysicalExpectation
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma negLogAvg_measurable {d:ℕ} (C:BoxChain d) (l:ℝ):Measurable (negLogAvg C l):=by
  unfold negLogAvg avgFun
  exact ((continuous_finset_prod _ (fun i _=>(continuous_hFun _ _).comp (continuous_apply i))).measurable.log).neg
lemma BFun_spatial_measurable {d:ℕ} (C:BoxChain d) (l:ℝ) (i:Fin d):
    Measurable (fun x:Fin d→ℝ=>BFun (C.s i) (C.r i l) (x i)):=by
  have he:(fun x:Fin d→ℝ=>BFun (C.s i) (C.r i l) (x i))=
    fun x=>if 0<productLoss C l x i then (1:ℝ) else 0:=by
    funext x;exact BFun_eq_loss_indicator (C.hs_pos i) (C.hr_pos i l) (x i)
  rw [he]
  exact measurable_const.piecewise (measurableSet_lt measurable_const ((measurable_pi_apply i).comp (productLoss_measurable C l))) measurable_const
lemma VFun_spatial_measurable {d:ℕ} (C:BoxChain d) (l:ℝ):Measurable (VFun C l):=by
  unfold VFun
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ (fun i _=>measurable_const.mul (BFun_spatial_measurable C l i))))

lemma actual_weighted_expectation {d:ℕ} (C:ActualBoxChain d) (l:ℝ) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ x,‖g x‖≤M):
    (∫ x,VFun C.toChain l x*g (negLogAvg C.toChain l x) ∂physicalMeasure C.toChain l)=
       kRate C.toChain l*(∑ J:Finset (Fin d),piWeight (mixP C l) J*expExpectation J g (tSum C.toChain l))+
       (1/2:ℝ)*∑ i:Fin d,sigma C.toChain i l*logRate C i l*
        (∑ J∈(univ:Finset (Finset (Fin d))).filter (fun J=>i∈J),
          piWeight (mixP C l) J*expExpectation J g (tSum C.toChain l)):=by
  let B:=C.toChain
  letI:=physicalMeasure_prob B l
  let P:=physicalMeasure B l
  let f:(Fin d→ℝ)→ℝ:=fun x=>g (negLogAvg B l x)
  let D:=fun i:Fin d=>fun x:Fin d→ℝ=>BFun (B.s i) (B.r i l) (x i)*f x
  have hf:Measurable f:=hg.measurable.comp (negLogAvg_measurable B l)
  have hi:Integrable f P:=boundedMeasurable_integrable hf ((norm_nonneg _).trans (hM 0)) (fun _=>hM _)
  have hI (i:Fin d):Integrable (D i) P:=by
    apply boundedMeasurable_integrable ((BFun_spatial_measurable B l i).mul hf) ((norm_nonneg _).trans (hM 0))
    intro x
    rw [abs_mul,abs_of_nonneg (BFun_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_right (BFun_le_one _ _ _) (abs_nonneg _)).trans (by simpa [f] using hM (negLogAvg B l x))
  let K:=kRate B l
  let a:=fun i:Fin d=>sigma B i l*logRate C i l
  have he:(fun x:Fin d→ℝ=>VFun B l x*f x)=(fun x=>K*f x+(1/2:ℝ)*∑ i:Fin d,a i*D i x):=by
    funext x
    unfold VFun K a D
    change (kRate B l+(1/2:ℝ)*∑ i:Fin d,sigma B i l*logRate C i l*BFun (B.s i) (B.r i l) (x i))*f x=_
    rw [add_mul,mul_assoc,sum_mul]
    congr 2
    apply sum_congr rfl;intro i _;ring
  change (∫ x,VFun B l x*f x ∂P)=_
  rw [he,integral_add (hi.const_mul K) ((integrable_finset_sum _ (fun i _=>(hI i).const_mul (a i))).const_mul _),
    integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _=>(hI i).const_mul (a i))]
  simp_rw [integral_const_mul]
  rw [show (∫ x,f x ∂P)=_ from actual_expectation B l hg hM]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [show (∫ x,D i x ∂P)=_ from actual_indicator_expectation B l i hg hM]
  rfl

def occupationF {d:ℕ} (C:ActualBoxChain d) (g:ℝ→ℝ) (l:ℝ):ℝ:=
    ∑ J:Finset (Fin d),piWeight (mixP C l) J*expExpectation J (testPrimitive g) (tSum C.toChain l)
def occupationRate {d:ℕ} (C:ActualBoxChain d) (g:ℝ→ℝ) (l:ℝ):ℝ:=
    ∫ x,VFun C.toChain l x*g (negLogAvg C.toChain l x) ∂physicalMeasure C.toChain l

theorem actual_occupation_primitive {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (hg:Continuous g)
    (hc:HasCompactSupport g):Primitive (occupationF C g) (occupationRate C g):=by
  classical
  obtain ⟨M,hM⟩:=hg.bounded_above_of_compact_support hc
  have ht:=tSum_primitive C
  have htm:=ht.nonnegative_rate_mono (kRate_nonneg C.toChain)
  have H (J:Finset (Fin d)):= (piWeight_primitive C J).mul
    (ht.comp_mono htm (kRate_nonneg C.toChain) (expExpectation_primitive J hg hc))
  have Hsum:=Primitive.sum _ _ H
  have hEq (l:ℝ):occupationRate C g l=
    ∑ J:Finset (Fin d), (
      (∑ i:Fin d,(if i∈J then pRate C i l else -pRate C i l)*otherWeight (mixP C l) J i)*
        expExpectation J (testPrimitive g) (tSum C.toChain l)+
      piWeight (mixP C l) J*(kRate C.toChain l*expExpectation J g (tSum C.toChain l))) :=by
    rw [occupationRate,actual_weighted_expectation C l hg hM,sum_add_distrib,mixture_derivative_exp C l hg hc,mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl;intro J _;ring
  have hFun:occupationRate C g=(fun l=>∑ J:Finset (Fin d), (
      (∑ i:Fin d,(if i∈J then pRate C i l else -pRate C i l)*otherWeight (mixP C l) J i)*
        expExpectation J (testPrimitive g) (tSum C.toChain l)+
      piWeight (mixP C l) J*(kRate C.toChain l*expExpectation J g (tSum C.toChain l)))) :=funext hEq
  unfold occupationF
  rw [hFun]
  exact Hsum

end
end R363
