import R466.ActualProductMaximal
namespace R466
open Set MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u

variable {X:Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SeparableSpace X] [Nonempty X]

abbrev BallIndex:=ℕ×{a:ℚ//0<a}
def denseBallCenter (a:BallIndex):X:=denseSeq X a.1
def denseBallRadius (a:BallIndex):ℝ:=(a.2.val:ℝ)
theorem denseBallRadius_pos (a:BallIndex):0<denseBallRadius a:=by unfold denseBallRadius;exact_mod_cast a.2.2

theorem denseBall_contains (x:X) {r:ℝ} (hr:0<r):
    ∃ a:BallIndex,closedBall x r⊆closedBall (denseBallCenter a:X) (denseBallRadius a) ∧
         closedBall (denseBallCenter a:X) (denseBallRadius a)⊆closedBall x (4*(4*r)) :=by
  obtain ⟨k,hk⟩:=(denseRange_denseSeq X).exists_dist_lt x hr
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (by linarith : 2*r<4*r)
  have hq:0<q:=by exact_mod_cast (show (0:ℝ)<(q:ℝ) from by linarith)
  let a:BallIndex:=(k,⟨q,hq⟩)
  refine ⟨a,?_,?_⟩
  · intro y hy
    change dist y (denseSeq X k)≤(q:ℝ)
    have H:=dist_triangle y x (denseSeq X k)
    change dist y x≤r at hy
    linarith
  · intro y hy
    have H:=dist_triangle y (denseSeq X k) x
    change dist y (denseSeq X k)≤(q:ℝ) at hy
    change dist y x≤4*(4*r)
    rw [dist_comm (denseSeq X k) x] at H
    linarith

/-- Positive-radius balls, without restricting the centre or the radius, are
dominated by actual countable balls with at most two doubling losses. -/
theorem arbitrary_ball_integral_bound (μ:Measure X) (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (f:X→ℝ≥0∞) (x y:X) (r:ℝ) (hr:0<r) (hy:y∈closedBall x r):
    (∫⁻ t in closedBall x r,f t ∂μ)≤
      ((D^2)*μ (closedBall x r))*countableBallMax μ (denseBallCenter (X:=X)) denseBallRadius f y :=by
  obtain ⟨a,ha,hb⟩:=denseBall_contains x hr
  let Q:=closedBall (denseBallCenter a:X) (denseBallRadius a)
  have h0:μ Q≠0:=hμ0 _ _ (denseBallRadius_pos a)
  have ht:μ Q≠∞:=hμt _ _ (denseBallRadius_pos a)
  have hVol:μ Q≤D^2*μ (closedBall x r):=by
    calc
      _≤μ (closedBall x (4*(4*r))):=measure_mono hb
      _≤D*μ (closedBall x (4*r)):=hD _ _ (by positivity)
      _≤D*(D*μ (closedBall x r)):=mul_le_mul_left' (hD _ _ hr.le) _
      _=_:=by rw [pow_two,mul_assoc]
  have hmax:ballAverage μ (denseBallCenter a) (denseBallRadius a) f≤
      countableBallMax μ (denseBallCenter (X:=X)) denseBallRadius f y:=by
    apply le_iSup_of_le a
    rw [indicator_of_mem (ha hy)]
  calc
    _≤∫⁻ t in Q,f t ∂μ:=lintegral_mono' (Measure.restrict_mono ha le_rfl) le_rfl
    _=μ Q*ballAverage μ (denseBallCenter a) (denseBallRadius a) f:=by
      unfold ballAverage
      exact (ENNReal.mul_div_cancel h0 ht).symm
    _≤_:=mul_le_mul' hVol hmax

/-- Actual arbitrary products of positive-radius balls: original rectangle
integrals dominated by the iterated countable maximal. -/
theorem arbitrary_rectangle_integral_bound (μ:Measure X) [SigmaFinite μ] (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f)
    (c:Fin d→X) (r:Fin d→ℝ) (hr:∀ j,0<r j) (y:Fin d→X) (hy:∀ j,y j∈closedBall (c j) (r j)):
    (∫⁻ x in univ.pi (fun j=>closedBall (c j) (r j)),f x ∂Measure.pi (fun _=>μ))≤
      (D^2)^d*(∏ j,μ (closedBall (c j) (r j)))*
         productBallMax μ (denseBallCenter (X:=X)) denseBallRadius d f y:=by
  induction d with
  | zero=>
    have hU:(univ.pi (fun j:Fin 0=>closedBall (c j) (r j)))=univ:=by ext x;simp
    rw [hU,Measure.restrict_univ]
    simp only [pow_zero,Finset.univ_eq_empty,Finset.prod_empty,mul_one,one_mul,productBallMax]
    have H:∀ x:Fin 0→X,f x=f y:=fun x=>congrArg f (Subsingleton.elim _ _)
    simp only [H,lintegral_const,Measure.pi_empty_univ,mul_one]
    exact le_rfl
  | succ n ih=>
    rw [Measure.restrict_pi_pi]
    rw [lintegral_product_split (fun j=>μ.restrict (closedBall (c j) (r j))) f hf]
    let g:X→ℝ≥0∞:=fun t=>productBallMax μ (denseBallCenter (X:=X)) denseBallRadius n
      (fun x=>f (Fin.cons t x)) (Fin.tail y)
    have hg:Measurable g:=
      (productBallMax_measurable_param μ denseBallCenter denseBallRadius n X (fun z=>f (Fin.cons z.1 z.2))
        (hf.comp measurable_cons)).comp measurable_prodMk_right
    let A:ℝ≥0∞:=(D^2)^n*(∏ j:Fin n,μ (closedBall (c j.succ) (r j.succ)))
    calc
      _≤∫⁻ t in closedBall (c 0) (r 0),A*g t ∂μ:=by
        apply lintegral_mono
        intro t
        have H:=ih (fun x=>f (Fin.cons t x)) (hf.comp (measurable_cons.comp measurable_prodMk_left))
          (fun j=>c j.succ) (fun j=>r j.succ) (fun j=>hr j.succ) (Fin.tail y) (fun j=>hy j.succ)
        rw [Measure.restrict_pi_pi] at H
        exact H
      _=A*(∫⁻ t in closedBall (c 0) (r 0),g t ∂μ):=lintegral_const_mul A hg
      _≤A*(((D^2)*μ (closedBall (c 0) (r 0)))*countableBallMax μ denseBallCenter denseBallRadius g (y 0)):=
        mul_le_mul_left' (arbitrary_ball_integral_bound μ D hD hμ0 hμt g _ _ _ (hr 0) (hy 0)) _
      _=_:=by
        unfold A
        rw [Fin.prod_univ_succ,pow_succ (D^2) n,productBallMax]
        unfold g
        ac_rfl

theorem arbitrary_rectangle_average_bound (μ:Measure X) [SigmaFinite μ] (D:ℝ≥0∞)
    (hD:∀ x r,0≤r→μ (closedBall x (4*r))≤D*μ (closedBall x r))
    (hμ0:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠0)
    (hμt:∀ (x:X) (r:ℝ),0<r→μ (closedBall x r)≠∞)
    (d:ℕ) (f:(Fin d→X)→ℝ≥0∞) (hf:Measurable f)
    (c:Fin d→X) (r:Fin d→ℝ) (hr:∀ j,0<r j) (y:Fin d→X) (hy:∀ j,y j∈closedBall (c j) (r j)):
    (∫⁻ x in univ.pi (fun j=>closedBall (c j) (r j)),f x ∂Measure.pi (fun _=>μ))/
        (Measure.pi (fun _:Fin d=>μ)) (univ.pi (fun j=>closedBall (c j) (r j))) ≤
      (D^2)^d*productBallMax μ (denseBallCenter (X:=X)) denseBallRadius d f y:=by
  rw [Measure.pi_pi]
  have h0:(∏ j,μ (closedBall (c j) (r j)))≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>hμ0 _ _ (hr j))
  have ht:(∏ j,μ (closedBall (c j) (r j)))≠∞:=ENNReal.prod_ne_top (fun j _=>hμt _ _ (hr j))
  apply (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ht)).mpr
  exact (arbitrary_rectangle_integral_bound μ D hD hμ0 hμt d f hf c r hr y hy).trans_eq (by ac_rfl)
end
end R466
