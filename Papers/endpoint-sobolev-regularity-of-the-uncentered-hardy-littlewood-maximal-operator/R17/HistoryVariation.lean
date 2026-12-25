import R17.HistoryIBPReceiver
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Full actual finite-depth signed integration-by-parts bound.
All scalar functions are true compactly supported Lipschitz functions,
all history probabilities are the actual finite Markov law, and the
increment envelope is the literal shared-radius oscillation estimate.
Neither global variation nor the integrated cancellation is assumed. -/
theorem finite_history_variation (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a) (hu0:∀a,0<a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j))
    (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hGL:∀k,LipschitzWith KG (G k)) (hHL:∀k,LipschitzWith KH (H k))
    (hGC:∀k,HasCompactSupport (G k)) (hHC:∀k,HasCompactSupport (H k))
    (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    (v:ℕ→X d→ℝ) (hvi:∀k,Integrable (v k) volume) (hv0:∀k x,0≤v k x)
    (hv:∀i k,i≤k→k≤N→∀x,|blockIncrement G H i k x|≤v k x)
    {γ:ℝ} (hγ:0≤γ):
    γ*(∫ x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤
      (∑k∈range (N+1),∫ x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
      (∑k∈range (N+1),∫ x,v k x*runDerivativeRate N P u k x ∂volume)+
      (1+γ)*(∑k∈range (N+1),∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume):=by
  let b:=spatialRunMass N P u
  choose Kb hKb using (fun k i n=>spatialRunMass_lipschitz N P u hu hum hP hPL k i n)
  have hB(k:ℕ)(i:Fin (N+1))(n:I)(x:X d):‖b k i n x‖≤(1:ℝ):=by
    have H:=spatialRunMass_bounds N P u hu hum hP k i n x
    simpa [b,Real.norm_of_nonneg H.1] using H.2
  have hBaseOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*‖gradient (H k) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (hHL k) (hHC k)).bdd_mul
      (hKb k i n).continuous.aestronglyMeasurable ⟨1,hB k i n⟩
  have hBase(k:ℕ):
      Integrable (fun x=>runStartRate N P u k x*‖gradient (H k) x‖) volume:=by
    simpa only [runStartRate,b,Finset.sum_mul] using
      (integrable_finset_sum (univ:Finset I) (fun n _=>hBaseOne k (timeTag N k) n))
  have hErrOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=
    (lipschitz_compact_cone_error_integrable (hGL k) (hGC k) (lab n) γ).bdd_mul
      (hKb k i n).continuous.aestronglyMeasurable ⟨1,hB k i n⟩
  have hErr(k:ℕ)(n:I):
      Integrable (fun x=>runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=by
    simpa only [runLabelRate,b,Finset.sum_mul] using
      (integrable_finset_sum (univ:Finset (Fin (N+1))) (fun i _=>hErrOne k i n))
  let A:=fun k:ℕ=>fun x:X d=>runStartRate N P u k x*‖gradient (H k) x‖
  let Z:=fun k:ℕ=>fun x:X d=>∑i:Fin (N+1),∑n:I,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)
  let V:=fun k:ℕ=>fun x:X d=>v k x*runDerivativeRate N P u k x
  let E:=fun k:ℕ=>fun x:X d=>∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ
  have hTerm(k:ℕ)(hk:k≤N)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)) volume ∧
      Integrable (fun x=>v k x*‖fderiv ℝ (b k i n) x‖) volume ∧
      (∫ x,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n) ∂volume)≤
        ∫ x,v k x*‖fderiv ℝ (b k i n) x‖ ∂volume:=by
    by_cases hi:i.val≤k
    · obtain ⟨K,hK⟩:=blockIncrement_lipschitz G H hGL hHL i.val k
      exact lipschitz_increment_IBP_bound (hKb k i n) hK (hB k i n)
        (blockIncrement_compact G H hGC hHC _ _) (hvi k) (hv0 k)
        (hv i.val k hi hk) (hlab n)
    · have he:b k i n=0:=spatialRunMass_future_zero N P u hu0 hk (lt_of_not_ge hi) n
      simp only [he,Pi.zero_apply,zero_mul,fderiv_zero,norm_zero,mul_zero,integrable_zero,integral_zero,le_refl,and_self]
  have hZi(k:ℕ)(hk:k≤N):Integrable (Z k) volume:=
    integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun n _=>(hTerm k hk i n).1))
  have hVi(k:ℕ)(hk:k≤N):Integrable (V k) volume:=by
    simpa only [V,runDerivativeRate,b,mul_sum] using
      (integrable_finset_sum (univ:Finset (Fin (N+1))) (fun i _=>
        integrable_finset_sum (univ:Finset I) (fun n _=>(hTerm k hk i n).2.1)))
  have hEi(k:ℕ):Integrable (E k) volume:=integrable_finset_sum _ (fun n _=>hErr k n)
  have hZV(k:ℕ)(hk:k≤N):(∫ x,Z k x ∂volume)≤∫ x,V k x ∂volume:=by
    unfold Z V runDerivativeRate
    simp_rw [mul_sum]
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun n _=>(hTerm k hk i n).1)),
      integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun n _=>(hTerm k hk i n).2.1))]
    apply sum_le_sum
    intro i _
    rw [integral_finset_sum _ (fun n _=>(hTerm k hk i n).1),
      integral_finset_sum _ (fun n _=>(hTerm k hk i n).2.1)]
    exact sum_le_sum (fun n _=>(hTerm k hk i n).2.2)
  have hAeG:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (G k) x:=
    ae_all_iff.mpr (fun k=>(hGL k).ae_differentiableAt (μ:=volume))
  have hAeH:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (H k) x:=
    ae_all_iff.mpr (fun k=>(hHL k).ae_differentiableAt (μ:=volume))
  have hAeQ:∀ᵐ x ∂(volume:Measure (X d)),∀i k,DifferentiableAt ℝ (blockMaximum G i k) x:=
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (fun k=>(blockMaximum_lipschitz G hGL i k).ae_differentiableAt (μ:=volume)))
  have hPoint:∀ᵐ x ∂(volume:Measure (X d)),
    γ*‖gradient (blockMaximum G 0 N) x‖≤
      (∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x):=by
    filter_upwards [hAeG,hAeH,hAeQ] with x hxG hxH hxQ
    exact fullMaximum_history_timeMajor N P u hu hu0 hum hP G H lab hlab hxG hxH hxQ hγ
  have hAS:Integrable (fun x=>∑k∈range (N+1),A k x) volume:=
    integrable_finset_sum _ (fun k _=>hBase k)
  have hZS:Integrable (fun x=>∑k∈range (N+1),Z k x) volume:=
    integrable_finset_sum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hES:Integrable (fun x=>∑k∈range (N+1),E k x) volume:=
    integrable_finset_sum _ (fun k _=>hEi k)
  have hL:Integrable (fun x=>γ*‖gradient (blockMaximum G 0 N) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (blockMaximum_lipschitz G hGL 0 N)
      (blockMaximum_compact G hGC 0 N)).const_mul γ
  have hI:=integral_mono_ae hL ((hAS.add hZS).add (hES.const_mul (1+γ))) hPoint
  change (∫ x,γ*‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume at hI
  have hRHS:(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume)=
      (∑k∈range (N+1),∫ x,A k x ∂volume)+(∑k∈range (N+1),∫ x,Z k x ∂volume)+(1+γ)*(∑k∈range (N+1),∫ x,E k x ∂volume):=by
    calc
      _=(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)+
          (∫ x,(1+γ)*(∑k∈range (N+1),E k x) ∂volume):=
        integral_add (hAS.add hZS) (hES.const_mul (1+γ))
      _=((∫ x,∑k∈range (N+1),A k x ∂volume)+(∫ x,∑k∈range (N+1),Z k x ∂volume))+
          (1+γ)*(∫ x,∑k∈range (N+1),E k x ∂volume):=by
        have h:=integral_add hAS hZS
        change (∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)=_ at h
        rw [h,integral_const_mul]
      _=_:=by
        rw [integral_finset_sum _ (fun k _=>hBase k),
          integral_finset_sum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk))),
          integral_finset_sum _ (fun k _=>hEi k)]
  rw [integral_const_mul,hRHS] at hI
  refine hI.trans ?_
  have hEeq(k:ℕ):(∫ x,E k x ∂volume)=∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume:=
    integral_finset_sum _ (fun n _=>hErr k n)
  simp_rw [hEeq]
  apply add_le_add_right
  exact add_le_add_left (sum_le_sum (fun k hk=>hZV k (Nat.le_of_lt_succ (mem_range.mp hk)))) _

end
end R17
