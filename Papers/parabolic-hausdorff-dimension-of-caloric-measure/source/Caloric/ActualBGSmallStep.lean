import Caloric.ActualBGStochasticDominance
import Caloric.ActualDeterministicHitContinuation
import Caloric.ActualStripEscapeBound

/-! True deterministic-step test of the bounded exit value. The
error is at most twice the datum bound times actual probability of
early first exit. Uniform on a positive-distance interior set this
probability is O(h^3) by the already proved actual coordinate ray
Laplace bound, not an analytic PDE assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Metric Real
set_option maxHeartbeats 1800000

def bgExitValue {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ᵇℝ)(z:SpaceTime n):ℝ:=
  ∫p:SpatialPath n,f (exitPoint .backward Ω z p) ∂wienerMeasure n

theorem bgExitPoint_joint_measurable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    Measurable (fun w:SpaceTime n×SpatialPath n=>exitPoint .backward Ω w.1 w.2):=
  (actual_trajectory_all_continuous .backward).measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp
      (actual_exitTime_joint_measurable (c:=.backward) hΩ)))

theorem bgExitValue_measurable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(f:SpaceTime n→ᵇℝ):
    Measurable (bgExitValue Ω f):=
  ((f.continuous.measurable.comp (bgExitPoint_joint_measurable hΩ)).stronglyMeasurable.integral_prod_right' (ν:=wienerMeasure n)).measurable

theorem bgExitValue_norm_le {n:ℕ}{Ω:Set (SpaceTime n)}(f:SpaceTime n→ᵇℝ)(z:SpaceTime n):
    ‖bgExitValue Ω f z‖≤‖f‖:=by
  unfold bgExitValue
  simpa [Measure.real,measure_univ] using (norm_integral_le_of_norm_le_const (μ:=wienerMeasure n)
    (f:=fun p:SpatialPath n=>f (exitPoint .backward Ω z p)) (ae_of_all _ fun p=>f.norm_coe_le_norm _))

theorem bgExitValue_eq_caloric {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω)
    (f:SpaceTime n→ᵇℝ):
    bgExitValue Ω f z=∫w,f w∂caloricMeasure (wienerMeasure n) .backward Ω z:=by
  rw [caloricMeasure,bg_finite_exit_all_paths hΩ hab hTime hz,Measure.restrict_univ,
    integral_map (exitPoint_measurable hΩ z).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rfl

def bgFreeStep {n:ℕ}(w:SpaceTime n→ℝ)(z:SpaceTime n)(h:ℝ≥0):ℝ:=
  ∫ p:SpatialPath n,w (trajectory .backward z p h) ∂wienerMeasure n

theorem bgExitValue_survival_eq {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {z:SpaceTime n}(hz:z∈Ω)(f:SpaceTime n→ᵇℝ)(h:ℝ≥0):
    let S:={p:SpatialPath n|(h:ℝ≥0∞)<exitTime .backward Ω z p}
    (∫p in S,f (exitPoint .backward Ω z p)∂wienerMeasure n)=
      ∫p in S,bgExitValue Ω f (trajectory .backward z p h)∂wienerMeasure n:=by
  intro S
  let P:=wienerMeasure n
  let R:=P.restrict S
  let F (p:SpatialPath n):SpaceTime n×SpatialPath n:=(trajectory .backward z p h,spatialPathShift h p)
  let V (p:SpatialPath n):SpaceTime n:=trajectory .backward z p h
  let G (w:SpaceTime n×SpatialPath n):ℝ:=f (exitPoint .backward Ω w.1 w.2)
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hV:Measurable V:=(continuous_trajectory_joint .backward z).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hF:Measurable F:=hV.prodMk (spatialPathShift_measurable h)
  have hG:Measurable G:=f.continuous.measurable.comp (bgExitPoint_joint_measurable hΩ)
  have hFrame:Measure.map F R=(Measure.map V R).prod P:=by
    let U (p:SpatialPath n):=actualFrame z.1 p h
    let W (p:SpatialPath n):=actualState z.1 p h
    have hEq:S=coordPast h ⁻¹' (pastHitEvent .backward Ω z h)ᶜ:=
      strictSurvival_past_set .backward hΩ hC z h
    have hLaw:Measure.map U R=(Measure.map W R).prod P:=by
      unfold R
      rw [hEq]
      exact deterministic_full_frame_law (wienerLaw_actual n) z.1 h
        (pastHitEvent_measurable .backward Ω z h).compl
    let v:StopState n→SpaceTime n:=fun w=>(w.2,timeMake (timeValue z.2-(h:ℝ)))
    have hv:Measurable v:=measurable_snd.prodMk measurable_const
    let Q:StopFrame n→SpaceTime n×SpatialPath n:=Prod.map v id
    have hQ:Measurable Q:=hv.prodMap measurable_id
    have hU:Measurable U:=(actualFrame_joint_continuous z.1).measurable.comp
      (measurable_id.prodMk measurable_const)
    have hW:Measurable W:=(actualState_joint_continuous z.1).measurable.comp
      (measurable_id.prodMk measurable_const)
    change Measure.map (Q∘U) R=(Measure.map (v∘W) R).prod P
    rw [←Measure.map_map hQ hU,hLaw,←Measure.map_prod_map _ _ hv measurable_id,
      Measure.map_id,Measure.map_map hv hW]
  have hRecord:∀ᵐp∂R,exitPoint .backward Ω z p=exitPoint .backward Ω (F p).1 (F p).2:=by
    filter_upwards [ae_restrict_mem hS] with p hp
    have hFin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exitTime_le_time_width hΩ hab hTime .backward hz p)
    have he:=exitTime_restart_eq (c:=.backward) hΩ z p h hp.le
    have hR:exitTime .backward Ω (F p).1 (F p).2≠⊤:=by
      intro hn
      change exitTime .backward Ω z p=(h:ℝ≥0∞)+exitTime .backward Ω (F p).1 (F p).2 at he
      rw [hn,add_top] at he
      exact hFin he
    have hNN:(exitTime .backward Ω z p).toNNReal=h+
      (exitTime .backward Ω (F p).1 (F p).2).toNNReal:=by
      rw [he,ENNReal.toNNReal_add ENNReal.coe_ne_top hR,ENNReal.toNNReal_coe]
    unfold exitPoint
    rw [hNN,actual_trajectory_restart]
  change (∫ p,f (exitPoint .backward Ω z p)∂R)=∫p,bgExitValue Ω f (V p)∂R
  have hI:Integrable G ((Measure.map V R).prod P):=Integrable.of_bound
    hG.aestronglyMeasurable ‖f‖ (ae_of_all _ fun _=>f.norm_coe_le_norm _)
  calc
    _=∫p,G (F p)∂R:=integral_congr_ae (hRecord.mono fun p hp=>congrArg f hp)
    _=∫w,G w∂Measure.map F R:=(integral_map hF.aemeasurable hG.aestronglyMeasurable).symm
    _=∫w,G w∂((Measure.map V R).prod P):=by rw [hFrame]
    _=∫w,bgExitValue Ω f w∂Measure.map V R:=integral_prod _ hI
    _=_:=integral_map hV.aemeasurable (bgExitValue_measurable hΩ f).aestronglyMeasurable

theorem bgExitValue_step_error {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    {z:SpaceTime n}(hz:z∈Ω)(f:SpaceTime n→ᵇℝ)(h:ℝ≥0):
    ‖bgFreeStep (bgExitValue Ω f) z h-bgExitValue Ω f z‖≤
      2*‖f‖*(wienerMeasure n {p:SpatialPath n|exitTime .backward Ω z p≤(h:ℝ≥0∞)}).toReal:=by
  let P:=wienerMeasure n
  let S:={p:SpatialPath n|(h:ℝ≥0∞)<exitTime .backward Ω z p}
  let F (p:SpatialPath n):ℝ:=f (exitPoint .backward Ω z p)
  let G (p:SpatialPath n):ℝ:=bgExitValue Ω f (trajectory .backward z p h)
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hF:Measurable F:=f.continuous.measurable.comp (exitPoint_measurable hΩ z)
  have hG:Measurable G:=(bgExitValue_measurable hΩ f).comp
    ((continuous_trajectory_joint .backward z).measurable.comp (measurable_id.prodMk measurable_const))
  have hFi:Integrable F P:=Integrable.of_bound hF.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _=>f.norm_coe_le_norm _)
  have hGi:Integrable G P:=Integrable.of_bound hG.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _=>bgExitValue_norm_le f _)
  have hZero:(∫p in S,G p-F p∂P)=0:=by
    rw [integral_sub hGi.integrableOn hFi.integrableOn]
    exact sub_eq_zero.mpr (bgExitValue_survival_eq hΩ hC hab hTime hz f h).symm
  change ‖(∫p,G p∂P)-(∫p,F p∂P)‖≤_
  rw [←integral_sub hGi hFi]
  change ‖∫p,(G-F) p∂P‖≤_
  rw [←integral_add_compl hS (hGi.sub hFi)]
  change ‖(∫p in S,G p-F p∂P)+(∫p in Sᶜ,G p-F p∂P)‖≤_
  rw [hZero,zero_add]
  have hB:∀ᵐp∂P.restrict Sᶜ,‖G p-F p‖≤2*‖f‖:=ae_of_all _ fun p=>
    (norm_sub_le (G p) (F p)).trans (by
      have h1:=bgExitValue_norm_le (Ω:=Ω) f (trajectory .backward z p h)
      change ‖G p‖≤‖f‖ at h1
      have h2:=f.norm_coe_le_norm (exitPoint .backward Ω z p)
      change ‖F p‖≤‖f‖ at h2
      linarith)
  refine (norm_integral_le_of_norm_le_const hB).trans_eq ?_
  rw [Measure.real,Measure.restrict_apply_univ]
  have hset:Sᶜ={p:SpatialPath n|exitTime .backward Ω z p≤(h:ℝ≥0∞)}:=by ext p;simp [S,not_lt]
  rw [hset]

/-- All genuine spatial coordinates are controlled by the finite
union of one-dimensional strip exits. The true parabolic clock
cannot cause an early exit during h<δ². -/
theorem bgInteriorEscape_power {n:ℕ}{Ω:Set (SpaceTime (n+1))}(hΩ:IsOpen Ω)
    {δ:ℝ}(hδ:0<δ){z:SpaceTime (n+1)}(hB:ball z δ⊆Ω){h:ℝ≥0}
    (hh:0<h)(hsmall:(h:ℝ)<δ^2):
    (wienerMeasure (n+1) {p|exitTime .backward Ω z p≤(h:ℝ≥0∞)}).toReal≤
      (12*(n+1:ℝ)*(4*((n+1:ℝ)/δ)^2)^3)*(h:ℝ)^3:=by
  let P:=wienerMeasure (n+1)
  let b:ℝ:=δ/(n+1:ℝ)
  have hb:0<b:=by positivity
  let S (i:Fin (n+1)):Set (SpatialPath (n+1)):=
    {p|exitTime .backward {y:SpaceTime (n+1)| |y.1 i-z.1 i|<b} z p≤(h:ℝ≥0∞)}
  have hsub:{p:SpatialPath (n+1)|exitTime .backward Ω z p≤(h:ℝ≥0∞)}⊆⋃i,S i:=by
    intro p hp
    obtain ⟨u,hu,hOut⟩:=(exitTime_le_iff_hit hΩ z p h).mp hp
    let w:=trajectory .backward z p u
    have hdist:δ≤dist w z:=le_of_not_gt (fun hlt=>hOut (hB hlt))
    have hsmall':√|timeValue w.2-timeValue z.2|<δ:=by
      have hD:timeValue w.2-timeValue z.2= -(u:ℝ):=by simp [w,trajectory,clockTime]
      rw [hD,abs_neg,abs_of_nonneg (show 0≤(u:ℝ) from u.2)]
      have hh':(u:ℝ)≤h:=by exact_mod_cast hu
      have hlt:=hh'.trans_lt hsmall
      nlinarith [Real.sq_sqrt (show 0≤(u:ℝ) from u.2),Real.sqrt_nonneg (u:ℝ)]
    have hspace:δ≤‖w.1-z.1‖:=by
      rw [parabolic_dist] at hdist
      exact le_of_not_gt fun hlt=>hdist.not_gt (max_lt hlt hsmall')
    have hCoord:∃i:Fin (n+1),b≤|w.1 i-z.1 i|:=by
      by_contra! hAll
      have hsq:‖w.1-z.1‖^2=∑ i : Fin (n+1),|w.1 i-z.1 i|^2:=by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs]
      have hlt:∑ i : Fin (n+1),|w.1 i-z.1 i|^2 < ∑ i : Fin (n+1),b^2:=by
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun i _=>by nlinarith [hAll i,abs_nonneg (w.1 i-z.1 i)])
      have hNat:1≤(n+1:ℝ):=by nlinarith [show 0≤(n:ℝ) by positivity]
      have he:(∑ i : Fin (n+1),b^2)≤δ^2:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        unfold b
        push_cast
        have hD:0<(n:ℝ)+1:=by positivity
        field_simp [hD.ne']
        nlinarith [sq_nonneg δ,hNat,mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hNat)]
      rw [←hsq] at hlt
      nlinarith [hspace,norm_nonneg (w.1-z.1),hlt.trans_le he]
    obtain ⟨i,hi⟩:=hCoord
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    have hOpen:IsOpen {y:SpaceTime (n+1)| |y.1 i-z.1 i|<b}:=
      isOpen_lt (((PiLp.continuous_apply 2 (fun _:Fin (n+1)=>ℝ) i).comp continuous_fst).sub continuous_const).abs continuous_const
    exact (exitTime_le_iff_hit hOpen z p h).2 ⟨u,hu,not_lt_of_ge hi⟩
  have hMeasure:P {p|exitTime .backward Ω z p≤(h:ℝ≥0∞)}≤
      ∑ i : Fin (n+1),2*ENNReal.ofReal (exp (-(b^2)/(4*(h:ℝ)))):=by
    refine (measure_mono (μ:=P) hsub).trans ?_
    refine (measure_iUnion_fintype_le P S).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    exact actualCoordinateCenteredStrip_escape i .backward z hb hh
  have hfin:(∑ i : Fin (n+1),2*ENNReal.ofReal (exp (-(b^2)/(4*(h:ℝ)))))≠⊤:=by
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hReal:=ENNReal.toReal_mono hfin hMeasure
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (exp_pos _).le] at hReal
  have hA:0<b^2/(4*(h:ℝ)):=by positivity
  have hExp:exp (-(b^2)/(4*(h:ℝ)))≤6/(b^2/(4*(h:ℝ)))^3:=by
    rw [neg_div,Real.exp_neg,←one_div]
    have H:=Real.pow_div_factorial_le_exp _ hA.le 3
    norm_num [Nat.factorial] at H
    refine (one_div_le_one_div_of_le (by positivity : 0<(b^2/(4*(h:ℝ)))^3/6) H).trans_eq ?_
    field_simp [hA.ne'] <;> ring
  refine hReal.trans ?_
  have hMult:=mul_le_mul_of_nonneg_left hExp (show 0≤2*(n+1:ℝ) by positivity)
  unfold b at *
  have hn:0<(n+1:ℝ):=by positivity
  have hhR:0<(h:ℝ):=hh
  convert hMult using 1 <;> push_cast <;> field_simp [hδ.ne',hn.ne',hhR.ne'] <;> ring

end Caloric.Actual
