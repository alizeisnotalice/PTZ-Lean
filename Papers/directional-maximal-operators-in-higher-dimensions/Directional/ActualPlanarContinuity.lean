import Directional.ActualPlanarLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Directional
open Set Filter MeasureTheory Metric
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2500000

def planeDet (b v:LiftPlane):ℝ:=b 0*v 1-b 1*v 0
def stripS (p b v x:LiftPlane):ℝ:=((x 0-p 0)*v 1-(x 1-p 1)*v 0)/planeDet b v
def stripT (p b v x:LiftPlane):ℝ:=(b 0*(x 1-p 1)-b 1*(x 0-p 0))/planeDet b v

lemma planeDet_ne_zero {b v:LiftPlane}(h:LinearIndependent ℝ ![b,v]):planeDet b v≠0:=by
  intro hd
  have hb:b≠0:=by
    intro h0
    exact one_ne_zero (((LinearIndependent.pair_iff).mp h 1 0 (by simp [h0])).1)
  by_cases h0:b 0=0
  · have h1:b 1≠0:=by
      intro hn
      apply hb
      ext i;fin_cases i <;> assumption
    have hv0:v 0=0:=by
      have H:=hd
      simp [planeDet,h0] at H
      exact H.resolve_left h1
    have he:(-v 1)•b+b 1•v=0:=by
      ext i
      fin_cases i <;> simp [h0,hv0] <;> ring
    exact h1 (((LinearIndependent.pair_iff).mp h (-v 1) (b 1) he).2)
  · have he:(-v 0)•b+b 0•v=0:=by
      ext i
      fin_cases i <;> simp [planeDet] at hd ⊢ <;> nlinarith
    exact h0 (((LinearIndependent.pair_iff).mp h (-v 0) (b 0) he).2)

lemma stripCoords_reconstruct {p b v x:LiftPlane}(h:planeDet b v≠0):
    x=p+stripS p b v x•b+stripT p b v x•v:=by
  ext i
  fin_cases i <;> simp [stripS,stripT] <;> field_simp [h] <;> unfold planeDet <;> ring
lemma stripCoords_on_param {p b v:LiftPlane}(h:planeDet b v≠0)(s t:ℝ):
    stripS p b v (p+s•b+t•v)=s∧stripT p b v (p+s•b+t•v)=t:=by
  constructor <;> simp [stripS,stripT] <;> field_simp [h] <;> unfold planeDet <;> ring
lemma planarStrip_mem_iff {p b v x:LiftPlane}(h:planeDet b v≠0)(a:ℝ):
    x∈planarStrip p b v a↔stripS p b v x∈Icc 0 1 ∧ stripT p b v x∈Icc a 1:=by
  constructor
  · rintro ⟨⟨s,t⟩,hq,rfl⟩
    change stripS p b v (p+s•b+t•v)∈Icc (0:ℝ) 1 ∧ stripT p b v (p+s•b+t•v)∈Icc a 1
    rw [(stripCoords_on_param h s t).1,(stripCoords_on_param h s t).2]
    exact hq
  · rintro ⟨hs,ht⟩
    exact ⟨⟨stripS p b v x,stripT p b v x⟩,⟨hs,ht⟩,(stripCoords_reconstruct h).symm⟩

lemma stripS_continuousAt {p b v x:LiftPlane}(h:planeDet b v≠0):
    ContinuousAt (fun v'=>stripS p b v' x) v:=by
  unfold stripS planeDet
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h
lemma stripT_continuousAt {p b v x:LiftPlane}(h:planeDet b v≠0):
    ContinuousAt (fun v'=>stripT p b v' x) v:=by
  unfold stripT planeDet
  exact ContinuousAt.div continuousAt_const (by fun_prop) h

lemma planar_line_null (p b:LiftPlane):volume (↑(AffineSubspace.mk' p (ℝ∙b)):Set LiftPlane)=0:=by
  apply Measure.addHaar_affineSubspace
  intro hTop
  have hEq:=congrArg AffineSubspace.direction hTop
  rw [AffineSubspace.direction_mk',AffineSubspace.direction_top] at hEq
  classical
  have H:Module.finrank ℝ (ℝ∙b) ≤ 1:=by
    simpa using (finrank_span_le_card (R:=ℝ) ({b}:Set LiftPlane))
  rw [hEq,finrank_top,finrank_euclideanSpace_fin] at H
  omega
lemma stripS_level_null {p b v:LiftPlane}(hd:planeDet b v≠0)(c:ℝ):
    volume {x|stripS p b v x=c}=0:=by
  apply measure_mono_null _ (planar_line_null (p+c•b) v)
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  rw [SetLike.mem_coe,AffineSubspace.mem_mk']
  change x-(p+c•b)∈ℝ∙v
  have H:=stripCoords_reconstruct (p:=p) (b:=b) (v:=v) (x:=x) hd
  rw [hx] at H
  have he:x-(p+c•b)=stripT p b v x•v:=calc
    _=(p+c•b+stripT p b v x•v)-(p+c•b):=congrArg (fun z:LiftPlane=>z-(p+c•b)) H
    _=_:=by abel
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
lemma stripT_level_null {p b v:LiftPlane}(hd:planeDet b v≠0)(c:ℝ):
    volume {x|stripT p b v x=c}=0:=by
  apply measure_mono_null _ (planar_line_null (p+c•v) b)
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  rw [SetLike.mem_coe,AffineSubspace.mem_mk']
  change x-(p+c•v)∈ℝ∙b
  have H:=stripCoords_reconstruct (p:=p) (b:=b) (v:=v) (x:=x) hd
  rw [hx] at H
  have he:x-(p+c•v)=stripS p b v x•b:=calc
    _=(p+stripS p b v x•b+c•v)-(p+c•v):=congrArg (fun z:LiftPlane=>z-(p+c•v)) H
    _=_:=by abel
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)

lemma eventually_interval_mem {X:Type*}{l:Filter X}{f:X→ℝ}{c a b:ℝ}
    (h:Tendsto f l (𝓝 c))(ha:c≠a)(hb:c≠b):
    ∀ᶠ x in l,f x∈Icc a b↔c∈Icc a b:=by
  by_cases H:c∈Icc a b
  · have h'l:a < c:=lt_of_le_of_ne H.1 ha.symm
    have h'u:c < b:=lt_of_le_of_ne H.2 hb
    filter_upwards [h.eventually (eventually_gt_nhds h'l),h.eventually (eventually_lt_nhds h'u)] with x hx hy
    exact ⟨fun _=>H,fun _=>⟨hx.le,hy.le⟩⟩
  · by_cases hh:c < a
    · filter_upwards [h.eventually (eventually_lt_nhds hh)] with x hx
      exact ⟨fun h=>False.elim ((not_le_of_gt hx) h.1),fun h=>False.elim (H h)⟩
    · have hc:b < c:=by
        by_contra hnot
        exact H ⟨le_of_not_gt hh,le_of_not_gt hnot⟩
      filter_upwards [h.eventually (eventually_gt_nhds hc)] with x hx
      exact ⟨fun h=>False.elim ((not_le_of_gt hx) h.2),fun h=>False.elim (H h)⟩

/-- Each finite strip membership is eventually constant away from the
actual four boundary lines. For any rank-two transverse input, the
nonzero determinant is preserved on a neighborhood. -/
theorem planarStrip_eventual_mem {I:Type*}[Fintype I](p b v:I→LiftPlane)(a:ℝ)
    (h:∀ i,LinearIndependent ℝ ![b i,v i]):
    ∀ᵐ x∂(volume:Measure LiftPlane),∀ᶠ v' in 𝓝 v,
      x∈planarStripUnion p b v' a↔x∈planarStripUnion p b v a:=by
  classical
  have hd:∀i,planeDet (b i) (v i)≠0:=fun i=>planeDet_ne_zero (h i)
  have hAE:∀ᵐ x∂(volume:Measure LiftPlane),∀i,
      stripS (p i) (b i) (v i) x≠0∧stripS (p i) (b i) (v i) x≠1∧
      stripT (p i) (b i) (v i) x≠a∧stripT (p i) (b i) (v i) x≠1:=by
    rw [ae_all_iff]
    intro i
    have hS0:∀ᵐ x∂(volume:Measure LiftPlane),stripS (p i) (b i) (v i) x≠0:=
      ae_iff.mpr (by simpa using stripS_level_null (p:=p i) (hd i) 0)
    have hS1:∀ᵐ x∂(volume:Measure LiftPlane),stripS (p i) (b i) (v i) x≠1:=
      ae_iff.mpr (by simpa using stripS_level_null (p:=p i) (hd i) 1)
    have hT0:∀ᵐ x∂(volume:Measure LiftPlane),stripT (p i) (b i) (v i) x≠a:=
      ae_iff.mpr (by simpa using stripT_level_null (p:=p i) (hd i) a)
    have hT1:∀ᵐ x∂(volume:Measure LiftPlane),stripT (p i) (b i) (v i) x≠1:=
      ae_iff.mpr (by simpa using stripT_level_null (p:=p i) (hd i) 1)
    filter_upwards [hS0,hS1,hT0,hT1] with x h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  filter_upwards [hAE] with x hx
  have hEach:∀i,∀ᶠv' in 𝓝 v,x∈planarStrip (p i) (b i) (v' i) a↔x∈planarStrip (p i) (b i) (v i) a:=by
    intro i
    have hD:Continuous (fun v':I→LiftPlane=>planeDet (b i) (v' i)):=by unfold planeDet;fun_prop
    have hDd:∀ᶠv' in 𝓝 v,planeDet (b i) (v' i)≠0:=
      hD.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hd i))
    have hv:ContinuousAt (fun v':I→LiftPlane=>v' i) v:=(continuous_apply i).continuousAt
    have hs:ContinuousAt (fun v':I→LiftPlane=>stripS (p i) (b i) (v' i) x) v:=
      ContinuousAt.comp' (f:=fun w:I→LiftPlane=>w i) (stripS_continuousAt (p:=p i) (x:=x) (hd i)) hv
    have ht:ContinuousAt (fun v':I→LiftPlane=>stripT (p i) (b i) (v' i) x) v:=
      ContinuousAt.comp' (f:=fun w:I→LiftPlane=>w i) (stripT_continuousAt (p:=p i) (x:=x) (hd i)) hv
    have hS:=eventually_interval_mem hs.tendsto (hx i).1 (hx i).2.1
    have hT:=eventually_interval_mem ht.tendsto (hx i).2.2.1 (hx i).2.2.2
    filter_upwards [hDd,hS,hT] with v' hD hS hT
    rw [planarStrip_mem_iff hD,planarStrip_mem_iff (hd i),hS,hT]
  have hAll:∀ᶠv' in 𝓝 v,∀ i,x∈planarStrip (p i) (b i) (v' i) a↔x∈planarStrip (p i) (b i) (v i) a:=
    eventually_all.mpr hEach
  filter_upwards [hAll] with v' h'
  simp only [planarStripUnion,mem_iUnion]
  exact exists_congr (fun i=>h' i)

theorem actual_planar_area_continuous {I:Type*}[Fintype I](p b v:I→LiftPlane){a:ℝ}
    (ha:0 ≤ a)(h:∀i,LinearIndependent ℝ ![b i,v i]):
    ContinuousAt (fun v'=>volume.real (planarStripUnion p b v' a)) v:=by
  classical
  let R:ℝ:=1+∑i, (‖p i‖+‖b i‖+‖v i‖+1)
  let C:=closedBall (0:LiftPlane) R
  have hRc:0 < R:=by dsimp [R];positivity
  have hV:∀ᶠ v' in 𝓝 v,∀i,‖v' i‖≤‖v i‖+1:=by
    apply eventually_all.mpr;intro i
    have hv:ContinuousAt (fun v':I→LiftPlane=>v' i) v:=(continuous_apply i).continuousAt
    exact hv.norm.tendsto.eventually (eventually_le_nhds (by linarith:‖v i‖<‖v i‖+1))
  have hC:∀ᶠv' in 𝓝 v,planarStripUnion p b v' a⊆C:=by
    filter_upwards [hV] with v' hv
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨⟨s,t⟩,hq,rfl⟩:=hi
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖p i+s•b i+t•v' i‖≤‖p i+s•b i‖+‖t•v' i‖:=norm_add_le _ _
      _ ≤ (‖p i‖+‖s•b i‖)+‖t•v' i‖:=add_le_add_right (norm_add_le _ _) _
      _≤‖p i‖+‖b i‖+‖v i‖+1:=by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq.1.1,abs_of_nonneg (ha.trans hq.2.1)]
        nlinarith [mul_le_mul_of_nonneg_right hq.1.2 (norm_nonneg (b i)),mul_le_mul_of_nonneg_right hq.2.2 (norm_nonneg (v' i)),hv i]
      _ ≤ R:=by
        have H:‖p i‖+‖b i‖+‖v i‖+1 ≤ ∑j:I,(‖p j‖+‖b j‖+‖v j‖+1):=
          Finset.single_le_sum (f:=fun j:I=>‖p j‖+‖b j‖+‖v j‖+1) (fun j _=>by positivity) (Finset.mem_univ i)
        dsimp [R];linarith
  let f:(I→LiftPlane)→LiftPlane→ℝ:=fun v'=>(planarStripUnion p b v' a).indicator (fun _=>1)
  let bound:LiftPlane→ℝ:=C.indicator (fun _=>1)
  have hF:∀ᶠv' in 𝓝 v,AEStronglyMeasurable (f v') volume:=
    Filter.Eventually.of_forall (fun v'=>(measurable_const.indicator (planarStripUnion_compact p b v' a).measurableSet).aestronglyMeasurable)
  have hBound:Integrable bound volume:=by
    rw [show bound=C.indicator (fun _=>1) from rfl,integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (by exact (isCompact_closedBall (0:LiftPlane) R).measure_lt_top.ne)
  have hDom:∀ᶠv' in 𝓝 v,∀ᵐ x∂volume,‖f v' x‖≤bound x:=by
    filter_upwards [hC] with v' hv
    exact Filter.Eventually.of_forall (fun x=>by
      by_cases hx:x∈planarStripUnion p b v' a
      · simp [f,bound,hx,hv hx]
      · simp [f,bound,hx,Set.indicator_nonneg])
  have hLim:∀ᵐx∂volume,Tendsto (fun v'=>f v' x) (𝓝 v) (𝓝 (f v x)):=by
    filter_upwards [planarStrip_eventual_mem p b v a h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with v' hh
    change f v x=f v' x
    by_cases h0:x∈planarStripUnion p b v a <;>
      simp [f,h0,hh]
  have H:=tendsto_integral_filter_of_dominated_convergence bound hF hDom hBound hLim
  have hEq:∀ v',∫x,f v' x=volume.real (planarStripUnion p b v' a):=by
    intro v'
    rw [show f v'=(planarStripUnion p b v' a).indicator (fun _=>1) from rfl,
      integral_indicator (planarStripUnion_compact p b v' a).measurableSet,integral_const]
    simp
  simpa only [hEq] using H
lemma planeDet_linearIndependent {b v:LiftPlane}(h:planeDet b v≠0):
    LinearIndependent ℝ ![b,v]:=by
  apply LinearIndependent.pair_iff.mpr
  intro s t h0
  have H0:=congrArg (fun w:LiftPlane=>w 0) h0
  have H1:=congrArg (fun w:LiftPlane=>w 1) h0
  change s*b 0+t*v 0=0 at H0
  change s*b 1+t*v 1=0 at H1
  have hs:s*planeDet b v=0:=by unfold planeDet;nlinarith [congrArg (fun x:ℝ=>x*v 1) H0,congrArg (fun x:ℝ=>x*v 0) H1]
  have ht:t*planeDet b v=0:=by unfold planeDet;nlinarith [congrArg (fun x:ℝ=>x*b 0) H1,congrArg (fun x:ℝ=>x*b 1) H0]
  exact ⟨(mul_eq_zero.mp hs).resolve_right h,(mul_eq_zero.mp ht).resolve_right h⟩

def realizedProjected {D:ℕ}(L:EVec D→ₗ[ℝ]LiftPlane)(S:Set (EVec D)):Set LiftPlane:=
  {v|v≠0∧∃u,axisAllowed S u∧L u=v}

/-- Literal finite approximate-displacement corollary: continuity is at
the fixed list of transverse strips, followed by true realized axes and
the planar lifting proposition. -/
theorem actual_planar_lift_approx {D:ℕ}(hD:2 ≤ D){I:Type*}[Fintype I][Nonempty I]
    (L:EVec D→ₗ[ℝ]LiftPlane)(hL:Function.Surjective L)
    (p b v:I→LiftPlane)(hTrans:∀i,LinearIndependent ℝ ![b i,v i])
    (S:Set (EVec D))(hCl:∀i,v i∈closure (realizedProjected L S))
    {δ γ:ℝ}(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1):
    ∃ T:Finset (ActualTube (EVec D)),T.Nonempty∧
      (∀P∈T,P.admissible δ∧axisAllowed S P.displacement) ∧ 0 < volume.real (tubeUnion T 1)∧
      (1-γ)*(volume.real (planarStripUnion p b v 0)/volume.real (planarStripUnion p b v (1/2)))≤
      volume.real (tubeUnion T 4)/volume.real (tubeUnion T 1):=by
  classical
  let gain:(I→LiftPlane)→ℝ:=fun v'=>
    volume.real (planarStripUnion p b v' 0)/volume.real (planarStripUnion p b v' (1/2))
  have hK:0 < volume.real (planarStripUnion p b v 0):=planarStripUnion_positive p b v hTrans (by norm_num)
  have hE:0 < volume.real (planarStripUnion p b v (1/2)):=planarStripUnion_positive p b v hTrans (by norm_num)
  have hGain:0 < gain v:=div_pos hK hE
  have hCont:ContinuousAt gain v:=(actual_planar_area_continuous p b v (by norm_num:0 ≤ (0:ℝ)) hTrans).div
    (actual_planar_area_continuous p b v (by norm_num:0 ≤ (1/2:ℝ)) hTrans) hE.ne'
  have hEv:∀ᶠ v' in 𝓝 v,(1-γ/2)*gain v < gain v':=
    hCont.tendsto.eventually (eventually_gt_nhds (by nlinarith))
  have hDets:∀ᶠ v' in 𝓝 v,∀i,planeDet (b i) (v' i)≠0:=by
    apply eventually_all.mpr
    intro i
    have hC:Continuous (fun v':I→LiftPlane=>planeDet (b i) (v' i)):=by unfold planeDet;fun_prop
    exact hC.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (planeDet_ne_zero (hTrans i)))
  obtain ⟨ε,hε,hN⟩:=Metric.eventually_nhds_iff.mp (hEv.and hDets)
  have hNear:∀i,∃z∈realizedProjected L S,dist (v i) z < ε:=fun i=>Metric.mem_closure_iff.mp (hCl i) ε hε
  choose w hw hdist using hNear
  have hW:dist w v < ε:=(dist_pi_lt_iff hε).mpr (fun i=>by rw [dist_comm];exact hdist i)
  have hWn:=hN hW
  have hTransW:∀i,LinearIndependent ℝ ![b i,w i]:=fun i=>planeDet_linearIndependent (hWn.2 i)
  have hLift:∀i,∃u,axisAllowed S u∧L u=w i:=fun i=>(hw i).2
  choose u hu hLu using hLift
  obtain ⟨T,hTn,hTa,hTp,hTg⟩:=actual_planar_lift hD L hL p b w hTransW u hLu S hu hδ (show 0 < γ/2 by positivity) (by linarith)
  refine ⟨T,hTn,hTa,hTp,?_⟩
  change (1-γ)*gain v ≤ _
  calc
    _ ≤ (1-γ/2)*((1-γ/2)*gain v):=by nlinarith [mul_nonneg (sq_nonneg γ) hGain.le]
    _ ≤ (1-γ/2)*gain w:=mul_le_mul_of_nonneg_left hWn.1.le (by linarith)
    _ ≤ _:=hTg
end
end Directional
