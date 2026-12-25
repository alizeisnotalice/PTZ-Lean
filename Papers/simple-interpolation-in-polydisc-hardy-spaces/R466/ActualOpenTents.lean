import R466.ActualRectangleMaximal
namespace R466
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
universe u

/-- Positive-length arcs in the actual circumference-one quotient. All choices
of open/closed endpoints are permitted, as are saturated full arcs. -/
structure CircleArc where
  carrier:Set Torus1
  center:Torus1
  radius:ℝ
  radius_pos:0<radius
  measurable_carrier:MeasurableSet carrier
  ball_subset:ball center radius⊆carrier
  subset_closedBall:carrier⊆closedBall center radius

def torusMeasure (d:ℕ):Measure (Fin d→Torus1):=Measure.pi (fun _=>volume)
def arcRectangle {d:ℕ} (I:Fin d→CircleArc):Set (Fin d→Torus1):=univ.pi (fun j=>(I j).carrier)
def receiverRectangle {d:ℕ} (N:ℕ) (z:Fin d→ℂ) (θ:Fin d→Torus1):Set (Fin d→Torus1):=
  univ.pi (fun j=>closedBall (θ j) ((2:ℝ)^N*(1-‖z j‖)))

def nodeInTent {d:ℕ} (U:Set (Fin d→Torus1)) (z:Fin d→ℂ) (θ:Fin d→Torus1):Prop:=
  ∃ I:Fin d→CircleArc,arcRectangle I⊆U ∧ ∀ j,θ j∈(I j).carrier ∧
    1-‖z j‖≤volume.real (I j).carrier

theorem circle_ball_pos (x:Torus1) (r:ℝ) (hr:0<r):volume (closedBall x r)≠0:=by
  rw [circle_volume,ENNReal.ofReal_ne_zero_iff]
  exact lt_min (by norm_num) (by linarith)

theorem circle_ball_finite (x:Torus1) (r:ℝ) (hr:0<r):volume (closedBall x r)≠∞:=by
  rw [circle_volume]
  exact ENNReal.ofReal_ne_top

theorem arc_mass_lower (I:CircleArc):ENNReal.ofReal (min 1 I.radius)≤volume I.carrier:=by
  calc
    _=volume (closedBall I.center (I.radius/2)):=by rw [circle_volume];congr 2;ring
    _≤_:=measure_mono (Set.Subset.trans (closedBall_subset_ball (by linarith [I.radius_pos])) I.ball_subset)

theorem arc_mass_finite (I:CircleArc):volume I.carrier≠∞:=
  ne_of_lt ((measure_mono I.subset_closedBall).trans_lt (lt_top_iff_ne_top.mpr (circle_ball_finite _ _ I.radius_pos)))

theorem arc_mass_ne_zero (I:CircleArc):volume I.carrier≠0:=by
  have H:0<ENNReal.ofReal (min 1 I.radius):=ENNReal.ofReal_pos.mpr (lt_min (by norm_num) I.radius_pos)
  exact ne_of_gt (H.trans_le (arc_mass_lower I))

theorem enlarged_arc_volume (I:CircleArc) (h L:ℝ) (hh:0<h) (hL:0<L)
    (hI:h≤volume.real I.carrier):
    volume (closedBall I.center (I.radius+L*h))≤
      ENNReal.ofReal (2+2*L)*volume I.carrier:=by
  have hmass0:0≤volume.real I.carrier:=ENNReal.toReal_nonneg
  have hmass: min 1 I.radius≤volume.real I.carrier:=by
    have H:=ENNReal.toReal_mono (arc_mass_finite I) (arc_mass_lower I)
    rw [ENNReal.toReal_ofReal (show 0≤min 1 I.radius from le_min (by norm_num) I.radius_pos.le)] at H
    exact H
  rw [circle_volume,←ENNReal.ofReal_toReal (arc_mass_finite I),←ENNReal.ofReal_mul (by linarith : 0≤2+2*L)]
  apply ENNReal.ofReal_le_ofReal
  change min 1 (2*(I.radius+L*h))≤(2+2*L)*volume.real I.carrier
  by_cases H:I.radius≤1
  · rw [min_eq_right H] at hmass
    exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hI hL.le])
  · rw [min_eq_left (le_of_not_ge H)] at hmass
    exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hmass hL.le])

def circleStrongMax {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) :=
  productBallMax volume (denseBallCenter (X:=Torus1)) denseBallRadius d f

theorem circleStrongMax_measurable {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f):
    Measurable (circleStrongMax f):=productBallMax_measurable volume _ _ d f hf

theorem circleStrongMax_strong_bounded {d:ℕ} (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f)
    (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K) {p:ℝ} (hp:1<p):
    (∫⁻ x,circleStrongMax f x^p ∂torusMeasure d)≤
      (ENNReal.ofReal (2^p)*(ENNReal.ofReal p*4)/ENNReal.ofReal (p-1))^d*
        (∫⁻ x,(f x)^p ∂torusMeasure d) :=
  productBallMax_strong_bounded volume 4 circle_volume_doubling denseBallCenter denseBallRadius
    (fun a=>(denseBallRadius_pos a).le)
    (fun a=>circle_ball_pos _ _ (denseBallRadius_pos a))
    (fun a=>circle_ball_finite _ _ (denseBallRadius_pos a)) hp d f hf K hK hfK

theorem receiver_point_maximal {d:ℕ} (N:ℕ) (U:Set (Fin d→Torus1)) (hU:MeasurableSet U)
    (z:Fin d→ℂ) (hz:∀ j,‖z j‖<1) (θ:Fin d→Torus1)
    (hTent:nodeInTent U z θ) (y:Fin d→Torus1) (hy:y∈receiverRectangle N z θ):
    1≤((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d*
      circleStrongMax (U.indicator (fun _=>1)) y:=by
  obtain ⟨I,hIU,hI⟩:=hTent
  let L:ℝ:=(2:ℝ)^N
  let Q:=arcRectangle I
  let r:Fin d→ℝ:=fun j=>(I j).radius+L*(1-‖z j‖)
  let Q':=univ.pi (fun j=>closedBall (I j).center (r j))
  let f: (Fin d→Torus1)→ℝ≥0∞:=U.indicator (fun _=>1)
  have hL:0<L:=by unfold L;positivity
  have hr:∀ j,0<r j:=fun j=>add_pos (I j).radius_pos (mul_pos hL (by linarith [hz j]))
  have hf:Measurable f:=measurable_const.indicator hU
  have hQ:MeasurableSet Q:=MeasurableSet.univ_pi (fun j=>(I j).measurable_carrier)
  have hQsub:Q⊆Q':=by
    intro x hx j hj
    have H: x j∈(I j).carrier:=hx j hj
    have H':dist (x j) (I j).center≤(I j).radius:=(I j).subset_closedBall H
    change dist (x j) (I j).center≤r j
    unfold r
    linarith [mul_pos hL (show 0<1-‖z j‖ by linarith [hz j])]
  have hyQ:∀ j,y j∈closedBall (I j).center (r j):=by
    intro j
    have H:dist (y j) (θ j)≤L*(1-‖z j‖):=hy j (mem_univ j)
    have H':dist (θ j) (I j).center≤(I j).radius:=(I j).subset_closedBall (hI j).1
    change dist (y j) (I j).center≤r j
    unfold r
    exact (dist_triangle _ _ _).trans (by linarith)
  have hQmass:torusMeasure d Q≠0:=by
    unfold Q arcRectangle torusMeasure
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun j _=>arc_mass_ne_zero (I j))
  have hQfinite:torusMeasure d Q≠∞:=by
    unfold Q arcRectangle torusMeasure
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun j _=>arc_mass_finite (I j))
  have hQ'vol:torusMeasure d Q'≤(ENNReal.ofReal (2+2*L))^d*torusMeasure d Q:=by
    unfold Q' Q arcRectangle torusMeasure
    rw [Measure.pi_pi,Measure.pi_pi]
    calc
      _≤∏ j,ENNReal.ofReal (2+2*L)*volume (I j).carrier:=Finset.prod_le_prod' (fun j _=>
        enlarged_arc_volume (I j) (1-‖z j‖) L (by linarith [hz j]) hL (hI j).2)
      _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hQint:torusMeasure d Q≤∫⁻ x in Q',f x ∂torusMeasure d:=by
    calc
      _=∫⁻ x,(Q.indicator (fun _=>1)) x ∂torusMeasure d:=by rw [lintegral_indicator_const hQ,one_mul]
      _=∫⁻ x in Q,(1:ℝ≥0∞) ∂torusMeasure d:=lintegral_indicator hQ _
      _=∫⁻ x in Q,f x ∂torusMeasure d:=by
        apply lintegral_congr_ae
        exact ae_restrict_of_forall_mem hQ (fun x hx=>by unfold f;rw [indicator_of_mem (hIU hx)])
      _≤_:=lintegral_mono' (Measure.restrict_mono hQsub le_rfl) le_rfl
  have H:=arbitrary_rectangle_integral_bound volume 4 circle_volume_doubling circle_ball_pos circle_ball_finite
    d f hf (fun j=>(I j).center) r hr y hyQ
  have H':(∫⁻ x in Q',f x ∂torusMeasure d)≤(4^2)^d*torusMeasure d Q'*circleStrongMax f y:=by
    unfold Q' torusMeasure
    rw [Measure.pi_pi]
    exact H
  have Hmass:torusMeasure d Q≤((ENNReal.ofReal (2+2*L))*4^2)^d*
      circleStrongMax f y*torusMeasure d Q:=by
    calc
      _≤_:=hQint
      _≤_:=H'
      _≤(4^2)^d*((ENNReal.ofReal (2+2*L))^d*torusMeasure d Q)*circleStrongMax f y:=
        mul_le_mul_right' (mul_le_mul_left' hQ'vol _) _
      _=_:=by rw [mul_pow];ac_rfl
  exact (ENNReal.mul_le_mul_right hQmass hQfinite).mp (by simpa only [one_mul] using Hmass)
/-- All-open-set estimate for a finite collection of actual tents, assuming
the already established finite receiver packing. -/
theorem finite_tent_mass_bound {ι:Type u} [Fintype ι] {d:ℕ} (N:ℕ)
    (U:Set (Fin d→Torus1)) (hU:MeasurableSet U)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1)
    (θ:ι→Fin d→Torus1) (hTent:∀ i,nodeInTent U (z i) (θ i))
    (P:ℝ≥0∞)
    (hPack:ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j))≤P*torusMeasure d (⋃ i,receiverRectangle N (z i) (θ i))):
    ENNReal.ofReal (∑ i,∏ j,oneWeight (z i j))≤
      P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
  let R:=⋃ i,receiverRectangle N (z i) (θ i)
  let B:ℝ≥0∞:=((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d
  let f:(Fin d→Torus1)→ℝ≥0∞:=U.indicator (fun _=>1)
  let m:=circleStrongMax f
  have hf:Measurable f:=measurable_const.indicator hU
  have hm:Measurable m:=circleStrongMax_measurable _ hf
  have hR:MeasurableSet R:=MeasurableSet.iUnion (fun i=>MeasurableSet.univ_pi (fun j=>measurableSet_closedBall))
  have hp:∀ x,(R.indicator (fun _=>1)) x≤B^2*(m x)^2:=by
    intro x
    by_cases hx:x∈R
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have H:=receiver_point_maximal N U hU (z i) (hz i) (θ i) (hTent i) x hi
      rw [indicator_of_mem hx,←mul_pow,←one_pow (M:=ℝ≥0∞) 2]
      exact pow_le_pow_left' H 2
    · simp [indicator_of_notMem hx]
  have Hmass:torusMeasure d R≤B^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
    calc
      _=∫⁻ x,R.indicator (fun _=>(1:ℝ≥0∞)) x ∂torusMeasure d:=by rw [lintegral_indicator_const hR,one_mul]
      _≤∫⁻ x,B^2*(m x)^2 ∂torusMeasure d:=lintegral_mono hp
      _=B^2*(∫⁻ x,(m x)^2 ∂torusMeasure d):=lintegral_const_mul _ (hm.pow_const _)
      _≤B^2*((32:ℝ≥0∞)^d*(∫⁻ x,f x^2 ∂torusMeasure d)):=by
        apply mul_le_mul_left'
        have H:=circleStrongMax_strong_bounded f hf 1 ENNReal.one_ne_top
          (fun x=>by by_cases hx:x∈U <;> simp [f,hx]) (p:=2) (by norm_num)
        norm_num [ENNReal.rpow_natCast (n:=2)] at H ⊢
        exact H
      _=_:=by
        have he:∀ x,f x^2=f x:=by
          intro x
          by_cases hx:x∈U <;> simp [f,hx]
        simp only [he,mul_assoc]
        rw [show (∫⁻ x,f x ∂torusMeasure d)=torusMeasure d U by unfold f;rw [lintegral_indicator_const hU,one_mul]]
  exact hPack.trans ((mul_le_mul_left' Hmass P).trans_eq (by unfold B;ac_rfl))

/-- Countable tent mass, not just a one-rectangle test. The finite packing must
hold for every finite subset of the original common node family. -/
theorem all_open_tent_mass {ι:Type u} {d:ℕ} (N:ℕ)
    (z:ι→Fin d→ℂ) (hz:∀ i j,‖z i j‖<1) (θ:ι→Fin d→Torus1)
    (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,∏ j,oneWeight (z i j))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (U:Set (Fin d→Torus1)) (hU:MeasurableSet U):
    (∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (∏ j,oneWeight (z i j)) else 0)≤
      P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d*torusMeasure d U:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  let T:=J.filter (fun i=>nodeInTent U (z i) (θ i))
  have hsub:∀ i∈T,nodeInTent U (z i) (θ i):=fun i hi=>(Finset.mem_filter.mp hi).2
  have hsum:(∑ i∈J,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (∏ j,oneWeight (z i j)) else 0)=
      ∑ i∈T, ENNReal.ofReal (∏ j,oneWeight (z i j)):=by rw [Finset.sum_filter]
  rw [hsum,←ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.prod_nonneg (fun j _=>(oneWeight_pos _ (hz i j)).le))]
  have hp:=hPack T
  have hUeq:(⋃ i∈T,receiverRectangle N (z i) (θ i))=⋃ i:↥T,receiverRectangle N (z i.val) (θ i.val):=by
    ext x
    simp
  rw [hUeq,←Finset.sum_attach] at hp
  rw [←Finset.sum_attach]
  exact finite_tent_mass_bound N U hU (fun i:↥T=>z i.val) (fun i j=>hz i.val j)
    (fun i:↥T=>θ i.val) (fun i=>hsub i.val i.property) P hp
end
end R466
