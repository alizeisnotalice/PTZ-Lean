import R17.CubeCompactCover
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}[Nonempty (Fin d)]

def dyadicTailRadius (R:ℝ)(m:ℕ):ℝ:=(2:ℝ)^m*R
def tailAnnulus (R:ℝ)(m:ℕ):Set (X d):={x|dyadicTailRadius R m≤‖x‖ ∧ ‖x‖≤2*dyadicTailRadius R m}
def tailOuterAnnulus (R:ℝ)(m:ℕ):Set (X d):={x|dyadicTailRadius R m/2<‖x‖ ∧ ‖x‖<4*dyadicTailRadius R m}

lemma tailAnnulus_compact (R:ℝ)(m:ℕ):IsCompact (tailAnnulus (d:=d) R m):=by
  have hC:IsClosed (tailAnnulus (d:=d) R m):=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0:X d) (2*dyadicTailRadius R m)).of_isClosed_subset hC
    (fun x hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2)

lemma tailOuterAnnulus_open (R:ℝ)(m:ℕ):IsOpen (tailOuterAnnulus (d:=d) R m):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma dyadicTailRadius_pos {R:ℝ}(hR:0<R)(m:ℕ):0<dyadicTailRadius R m:=by unfold dyadicTailRadius;positivity

lemma tailAnnulus_covers {R:ℝ}(hR:0<R):{x:X d|R<‖x‖}⊆⋃m:ℕ,tailAnnulus R m:=by
  intro x hx
  change R<‖x‖ at hx
  have hT:Tendsto (fun m:ℕ=>dyadicTailRadius R m) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).atTop_mul_const hR
  have hExists:∃m:ℕ,‖x‖≤dyadicTailRadius R m:=(hT.eventually_ge_atTop ‖x‖).exists
  let k:=Nat.find hExists
  have hk:‖x‖≤dyadicTailRadius R k:=Nat.find_spec hExists
  have hkpos:0<k:=by
    by_contra hn
    have hz:k=0:=by omega
    have H:=hx
    rw [hz,dyadicTailRadius,pow_zero,one_mul] at hk
    linarith
  let m:=k-1
  have hm:m<k:=by unfold m;omega
  have h1:dyadicTailRadius R m≤‖x‖:=le_of_lt (lt_of_not_ge (Nat.find_min hExists hm))
  have h2:dyadicTailRadius R k=2*dyadicTailRadius R m:=by
    unfold dyadicTailRadius
    rw [show k=m+1 by unfold m;omega,pow_succ]
    ring
  exact mem_iUnion.mpr ⟨m,h1,hk.trans_eq h2⟩

/-- The actual compact annulus mesh triple neighborhoods stay in one
slightly larger annulus, with a strictly positive margin. -/
lemma tailAnnulus_buffer {R:ℝ}(hR:0<R)(m:ℕ):
    cthickening (dyadicTailRadius R m/4) (tailAnnulus (d:=d) R m)⊆tailOuterAnnulus R m:=by
  let r:=dyadicTailRadius R m
  have hr:0<r:=dyadicTailRadius_pos hR m
  intro x hx
  have hNear:x∈thickening (r/3) (tailAnnulus (d:=d) R m):=
    cthickening_subset_thickening' (by positivity:0<r/3) (by linarith:r/4<r/3) _ hx
  obtain ⟨y,hy,hd⟩:=mem_thickening_iff.mp hNear
  have hN1:‖x‖≤‖y‖+dist x y:=by
    rw [dist_eq_norm]
    have H:=norm_add_le (x-y) y
    rw [sub_add_cancel] at H
    linarith
  have hN2:‖y‖≤‖x‖+dist x y:=by
    rw [dist_comm,dist_eq_norm]
    have H:=norm_add_le (y-x) x
    rw [sub_add_cancel] at H
    linarith
  change r≤‖y‖∧‖y‖≤2*r at hy
  change r/2<‖x‖∧‖x‖<4*r
  exact ⟨by linarith [hy.1,hd],by linarith [hy.2,hd]⟩

lemma tailOuterAnnulus_subset {R:ℝ}(hR:0<R)(m:ℕ):tailOuterAnnulus (d:=d) R m⊆{x|R/2<‖x‖}:=by
  intro x hx
  have H:R≤dyadicTailRadius R m:=by unfold dyadicTailRadius;exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)))
  change R/2<‖x‖
  linarith [hx.1]

lemma tailOuterAnnulus_overlap_order {R:ℝ}(hR:0<R){m n:ℕ}{x:X d}
    (hm:x∈tailOuterAnnulus R m)(hn:x∈tailOuterAnnulus R n)(hmn:m≤n):n < m+3:=by
  by_contra h
  push_neg at h
  have H:dyadicTailRadius R (m+3)≤dyadicTailRadius R n:=by
    unfold dyadicTailRadius
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) h) hR.le
  have he:dyadicTailRadius R (m+3)=8*dyadicTailRadius R m:=by unfold dyadicTailRadius;rw [pow_add];norm_num;ring
  rw [he] at H
  linarith [hm.2,hn.1]

/-- Bounded overlap over all dyadic annuli: at each point at most
three of the enlarged annuli are present, all outside radius R/2. -/
theorem tailOuterAnnuli_measure_sum (μ:Measure (X d)){R:ℝ}(hR:0<R):
    ∑'m:ℕ,μ (tailOuterAnnulus R m)≤(3:ℝ≥0∞)*μ {x|R/2<‖x‖}:=by
  let f:=fun m:ℕ=>(tailOuterAnnulus (d:=d) R m).indicator (fun _=>(1:ℝ≥0∞))
  have hM(m:ℕ):Measurable (f m):=measurable_const.indicator (tailOuterAnnulus_open R m).measurableSet
  have he(m:ℕ):μ (tailOuterAnnulus R m)=∫⁻x,f m x ∂μ:=by
    unfold f
    rw [lintegral_indicator (tailOuterAnnulus_open R m).measurableSet,setLIntegral_const,one_mul]
  simp_rw [he]
  rw [←lintegral_tsum (fun m=>(hM m).aemeasurable)]
  let O:Set (X d):={x|R/2<‖x‖}
  have hO:MeasurableSet O:=(isOpen_lt continuous_const continuous_norm).measurableSet
  calc
    _≤∫⁻ x,O.indicator (fun _=>(3:ℝ≥0∞)) x ∂μ:=by
      apply lintegral_mono
      intro x
      change (∑'m:ℕ,f m x)≤_
      by_cases hE:∃m:ℕ,x∈tailOuterAnnulus R m
      · let m:=Nat.find hE
        have hm:=Nat.find_spec hE
        have hxO:x∈O:=tailOuterAnnulus_subset hR m hm
        rw [indicator_of_mem hxO]
        have hS:∀n:ℕ,n∉Finset.Ico m (m+3)→f n x=0:=by
          intro n hn
          apply indicator_of_notMem
          intro h
          apply hn
          apply Finset.mem_Ico.mpr
          have hmn:m≤n:=Nat.find_min' hE h
          exact ⟨hmn,tailOuterAnnulus_overlap_order hR hm h hmn⟩
        rw [tsum_eq_sum hS]
        have H:(∑n∈Finset.Ico m (m+3),f n x)≤∑n∈Finset.Ico m (m+3),(1:ℝ≥0∞):=by
          apply Finset.sum_le_sum
          intro n hn
          unfold f
          by_cases h:x∈tailOuterAnnulus R n <;> simp [h]
        exact H.trans_eq (by simp)
      · have H:∀m:ℕ,f m x=0:=fun m=>indicator_of_notMem (fun h=>hE ⟨m,h⟩) _
        simp [H]
    _=_:=by rw [lintegral_indicator hO,setLIntegral_const]

end
end R17
