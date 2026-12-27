import Caloric.ActualJWMonomialLocal

/-! Flatten actual Green potential on finite disjoint compact
connected plateaus carrying the obstacles. All continuity,
properness, isolated births, local minimizer classification and
actual local-sector certificates are derived from the literal
frontier and outward collar geometry. Source-only. -/
noncomputable section
open scoped Topology Classical MeasureTheory ENNReal NNReal BigOperators
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real
set_option maxHeartbeats 4000000

def jwFlattenGreen {ι:Type*}(G:ℂ→ℝ)(P:ι→Set ℂ)(c:ι→ℝ)(z:ℂ):ℝ:=
  if h:∃i,z∈P i then c (Classical.choose h) else G z

theorem jwFlattenGreen_on {ι:Type*}{G:ℂ→ℝ}{P:ι→Set ℂ}{c:ι→ℝ}
    (hDisj:Pairwise (fun i j=>Disjoint (P i) (P j))){i:ι}{z:ℂ}(hz:z∈P i):
    jwFlattenGreen G P c z=c i:=by
  unfold jwFlattenGreen
  have h:∃j,z∈P j:=⟨i,hz⟩
  rw [dif_pos h]
  have he:Classical.choose h=i:=by
    by_contra hn
    exact Set.disjoint_left.mp (hDisj hn) (Classical.choose_spec h) hz
  rw [he]

theorem jwFlattenGreen_off {ι:Type*}{G:ℂ→ℝ}{P:ι→Set ℂ}{c:ι→ℝ}
    {z:ℂ}(hz:z∉⋃i,P i):
    jwFlattenGreen G P c z=G z:=by
  unfold jwFlattenGreen
  rw [dif_neg (fun h=>by obtain ⟨i,hi⟩:=h;exact hz (mem_iUnion.mpr ⟨i,hi⟩))]

theorem jwFlattenGreen_eventually_off {ι:Type*}[Fintype ι]
    {G:ℂ→ℝ}{P:ι→Set ℂ}{c:ι→ℝ}(hClosed:∀i,IsClosed (P i))
    {z:ℂ}(hz:z∉⋃i,P i):
    jwFlattenGreen G P c=ᶠ[𝓝 z]G:=by
  have hC:IsClosed (⋃i,P i):=isClosed_iUnion_of_finite hClosed
  filter_upwards [hC.isOpen_compl.mem_nhds hz] with w hw
  exact jwFlattenGreen_off hw

theorem jwFlattenGreen_continuous {ι:Type*}[Fintype ι]
    {G:ℂ→ℝ}{P:ι→Set ℂ}{c:ι→ℝ}
    (hClosed:∀i,IsClosed (P i))(hDisj:Pairwise (fun i j=>Disjoint (P i) (P j)))
    (hCont:ContinuousOn G (⋃i,interior (P i))ᶜ)
    (hFront:∀i,∀z∈frontier (P i),G z=c i):
    Continuous (jwFlattenGreen G P c):=by
  let F:=jwFlattenGreen G P c
  let A:=⋃i,P i
  let B:=(⋃i,interior (P i))ᶜ
  have hA:IsClosed A:=isClosed_iUnion_of_finite hClosed
  have hB:IsClosed B:=(isOpen_iUnion fun _=>isOpen_interior).isClosed_compl
  have hFA:ContinuousOn F A:=(locallyFinite_of_finite P).continuousOn_iUnion hClosed
    (fun i=>continuousOn_const.congr (fun z hz=>jwFlattenGreen_on hDisj hz))
  have hEq:EqOn F G B:=by
    intro z hz
    by_cases hin:z∈A
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hin
      have hNot:z∉interior (P i):=fun h=>hz (mem_iUnion.mpr ⟨i,h⟩)
      have hFr:z∈frontier (P i):=by rw [frontier,(hClosed i).closure_eq];exact ⟨hi,hNot⟩
      exact (jwFlattenGreen_on hDisj hi).trans (hFront i z hFr).symm
    · exact jwFlattenGreen_off hin
  have hFB:ContinuousOn F B:=hCont.congr hEq
  have hU:A∪B=univ:=by
    apply eq_univ_of_forall
    intro z
    by_cases hz:z∈A
    · exact Or.inl hz
    · exact Or.inr (fun h=>hz (iUnion_mono (fun _=>interior_subset) h))
  exact continuousOn_univ.mp (hU ▸ (hFA.union_of_isClosed hFB hA hB))

theorem jwFlattenGreen_birth {ι:Type*}{G:ℂ→ℝ}{P O:ι→Set ℂ}{c:ι→ℝ}
    (hDisj:Pairwise (fun i j=>Disjoint (P i) (P j)))
    (hO:∀i,IsOpen (O i))(hSub:∀i,P i⊆O i)
    (hOther:∀i j,i≠j→Disjoint (O i) (P j))
    (hCollar:∀i,∀z∈O i,z∉P i→c i<G z)(i:ι):
    Disjoint (P i) (closure (jwStrictSublevel (jwFlattenGreen G P c) (c i))):=by
  apply Set.disjoint_left.mpr
  intro z hz hzC
  obtain ⟨w,hw⟩:=mem_closure_iff_nhds.mp hzC (O i) ((hO i).mem_nhds (hSub i hz))
  by_cases hwP:w∈P i
  · have h:=jwFlattenGreen_on (G:=G) (c:=c) hDisj hwP
    exact (not_lt_of_ge h.ge) hw.2
  · have hOut:w∉⋃j,P j:=by
      intro hin
      obtain ⟨j,hj⟩:=mem_iUnion.mp hin
      by_cases he:i=j
      · exact hwP (he.symm ▸ hj)
      · exact Set.disjoint_left.mp (hOther i j he) hw.1 hj
    have hE:=jwFlattenGreen_off (G:=G) (c:=c) hOut
    have hL:c i<G w:=hCollar i w hw.1 hwP
    have hGe:c i≤jwFlattenGreen G P c w:=by rw [hE];exact hL.le
    exact hGe.not_gt hw.2

/-- Actual local monomial chart transferred to the flattened value.
Every exterior point has finite order (zero at regular points)
provided the true compact-carrier exterior is preconnected. -/
theorem jwFlattenGreen_chart {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(γ:ℝ)
    {P:ι→Set ℂ}{c:ι→ℝ}(hClosed:∀i,IsClosed (P i))
    (hCover:K⊆⋃i,interior (P i))
    {z:ℂ}(hz:z∉⋃i,P i){m:ℕ}(hm:analyticOrderAt (jwCauchy μ K) z=m):
    let F:=jwFlattenGreen (fun w=>jwExteriorPotential μ K w+γ) P c
    ∃a:ℂ,a≠0∧∃e:OpenPartialHomeomorph ℂ ℂ,z∈e.source∧e z=0∧
      (fun w=>F w-F z)=ᶠ[𝓝 z](fun w=>(a*(e w)^(m+1)).re):=by
  have hzK:z∉K:=fun h=>hz ((iUnion_mono (fun _=>interior_subset)) (hCover h))
  obtain ⟨a,ha,e,hMem,hZero,hEq⟩:=jw_actual_Green_critical_normal_form μ hK γ hzK hm
  let F:=jwFlattenGreen (fun w=>jwExteriorPotential μ K w+γ) P c
  have hFlat:F=ᶠ[𝓝 z](fun w=>jwExteriorPotential μ K w+γ):=jwFlattenGreen_eventually_off hClosed hz
  refine ⟨a,ha,e,hMem,hZero,?_⟩
  have hzFlat:=hFlat.eq_of_nhds
  filter_upwards [hFlat,hEq] with w hw hw'
  change F w-F z=_
  rw [hw,hzFlat]
  exact hw'

theorem jwGreen_finite_order_everywhere (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)(hConn:IsPreconnected Kᶜ)
    {R:ℝ}(hR:0≤R)(hRad:∀a∈K,‖a‖≤R)
    {z:ℂ}(hz:z∉K):
    ∃m:ℕ,analyticOrderAt (jwCauchy μ K) z=m:=by
  by_cases h: jwCauchy μ K z=0
  · obtain ⟨m,_,hm,_⟩:=jwCauchy_critical_finite_order μ hK hMass hConn hR hRad hz h
    exact ⟨m,hm⟩
  · exact ⟨0,(jwCauchy_analyticOn_exterior μ hK z hz).analyticOrderAt_eq_zero.mpr h⟩

theorem jwFlattenGreen_proper {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)(γ:ℝ)
    {P:ι→Set ℂ}{c:ι→ℝ}(hP:∀i,IsCompact (P i))
    (hCont:Continuous (jwFlattenGreen (fun w=>jwExteriorPotential μ K w+γ) P c)):
    ∀t:ℝ,IsCompact {z|jwFlattenGreen (fun w=>jwExteriorPotential μ K w+γ) P c z≤t}:=by
  let G(w:ℂ):ℝ:=jwExteriorPotential μ K w+γ
  let F:=jwFlattenGreen G P c
  obtain ⟨R,hR,hRad⟩:=hK.isBounded.exists_pos_norm_lt
  obtain ⟨B,hB,hPR⟩:=(isCompact_iUnion hP).isBounded.exists_pos_norm_lt
  intro t
  let L:=B+2*R+Real.exp (t-γ+2)+2
  have hL:0<L:=by unfold L;positivity
  refine (isCompact_closedBall (0:ℂ) L).of_isClosed_subset (isClosed_le hCont continuous_const) ?_
  intro z hz
  by_contra hNo
  have hZ:L<‖z‖:=by simpa [mem_closedBall,dist_zero_right] using hNo
  have hOut:z∉⋃i,P i:=by intro h;have hh:=hPR z h;unfold L at hZ;linarith [Real.exp_pos (t-γ+2)]
  have hF:F z=G z:=jwFlattenGreen_off hOut
  have hZ0:0<‖z‖:=hL.trans hZ
  have hBig:2*R≤‖z‖:=by unfold L at hZ;linarith [Real.exp_pos (t-γ+2)]
  have hErr:=jwExteriorPotential_infinity_error μ hK hMass hR.le
    (fun w hw=>(hRad w hw).le) hZ0 hBig
  have hSmall:2*R/‖z‖≤1:=(div_le_one hZ0).2 hBig
  have hLog: t-γ+2<Real.log ‖z‖:=by
    have hLt:Real.exp (t-γ+2)<‖z‖:=by unfold L at hZ;linarith
    simpa using Real.log_lt_log (Real.exp_pos _) hLt
  have hErr':Real.log ‖z‖-1≤jwExteriorPotential μ K z:=by
    have h:=abs_le.mp hErr
    linarith [h.1]
  change F z≤t at hz
  rw [hF] at hz
  unfold G at hz
  linarith

#print axioms jwFlattenGreen_continuous
#print axioms jwFlattenGreen_birth
#print axioms jwFlattenGreen_chart
#print axioms jwFlattenGreen_proper
end Caloric.Actual
