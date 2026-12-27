import Caloric.ActualJWFlattenedGreen

/-! Actual weighted Jones–Wolff critical bound for disjoint compact
connected level plateau carriers with strict exterior collars.
The actual critical set is finite by analytic isolated zeros on a
compact exterior hull, and each actual order is counted. The
local saddle sectors and weighted connected graph proof derive
the bound, without a global Jordan turning theorem. Source-only. -/
noncomputable section
open scoped Topology Classical MeasureTheory ENNReal NNReal BigOperators
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real Finset
set_option maxHeartbeats 4500000

theorem jw_actual_exterior_critical_finite {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)
    (hConn:IsPreconnected Kᶜ)(P:ι→Set ℂ)
    (hCover:K⊆⋃i,interior (P i)):
    {z|z∉(⋃i,P i)∧jwCauchy μ K z=0}.Finite:=by
  obtain ⟨R,hR,hRbound⟩:=hK.isBounded.exists_pos_norm_lt
  have hRad:∀z∈K,‖z‖≤R:=fun z hz=>(hRbound z hz).le
  let D:=closedBall (0:ℂ) (2*R+1)\(⋃i,interior (P i))
  have hD:IsCompact D:=(isCompact_closedBall _ _).diff (isOpen_iUnion fun _=>isOpen_interior)
  have hDK:D⊆Kᶜ:=fun z hz h=>hz.2 (hCover h)
  have hAna:=jwCauchy_analyticOn_exterior μ hK
  obtain ⟨z,hz,hNE⟩:=jwCauchy_exterior_nonzero μ hK hMass hR.le hRad
  have hNe:∀ᶠw in Filter.codiscreteWithin Kᶜ,jwCauchy μ K w≠0:=
    (hAna.eqOn_zero_or_eventually_ne_zero_of_preconnected hConn).resolve_left
      (fun h=>hNE (h hz))
  have hNeD:∀ᶠw in Filter.codiscreteWithin D,jwCauchy μ K w≠0:=
    hNe.filter_mono (Filter.codiscreteWithin_mono hDK)
  have hFin: (D\{z|jwCauchy μ K z≠0}).Finite:=
    hD.finite_sdiff_of_mem_codiscreteWithin hNeD
  apply hFin.subset
  intro w hw
  refine ⟨⟨?_,?_⟩,by simpa using hw.2⟩
  · rw [mem_closedBall,dist_zero_right]
    by_contra! hBig
    have hPos:0<‖w‖:=by linarith
    have hErr:=jwCauchy_scaled_error μ hK hMass hR.le hRad hPos (by linarith : 2*R≤‖w‖)
    rw [hw.2,mul_zero,zero_sub,norm_neg,norm_one] at hErr
    have h:= (le_div_iff₀ hPos).mp hErr
    linarith
  · exact fun h=>hw.1 ((iUnion_mono fun _=>interior_subset) h)

/-- The actual critical sum is at least the sum of the chosen level
heights minus one chosen root height. Taking a maximal root gives
the exact weighted combinatorial inequality in JW Lemma 3.1.
No premise states its conclusion or a global level count. -/
theorem jw_actual_Green_weighted_critical {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)
    (hConn:IsPreconnected Kᶜ)(γ:ℝ)
    (P O:ι→Set ℂ)(c:ι→ℝ)(a:ι→ℂ)(root:ι)
    (hP:∀i,IsCompact (P i))(hPconn:∀i,IsConnected (P i))
    (hA:∀i,a i∈P i)(hDisj:Pairwise (fun i j=>Disjoint (P i) (P j)))
    (hCover:K⊆⋃i,interior (P i))
    (hHeight:∀i,0≤c i)
    (hFront:∀i,∀z∈frontier (P i),jwExteriorPotential μ K z+γ=c i)
    (hO:∀i,IsOpen (O i))(hSub:∀i,P i⊆O i)
    (hOther:∀i j,i≠j→Disjoint (O i) (P j))
    (hCollar:∀i,∀z∈O i,z∉P i→c i<jwExteriorPotential μ K z+γ)
    (hNonneg:∀z∉K,0≤jwExteriorPotential μ K z+γ):
    ∃Z:Finset ℂ,∃m:ℂ→ℕ,
      (∀z,z∈Z↔z∉(⋃i,P i)∧jwCauchy μ K z=0)∧
      (∀z∈Z,0<m z∧analyticOrderAt (jwCauchy μ K) z=m z)∧
      (∑i,c i)-c root≤∑z∈Z,(m z:ℝ)*(jwExteriorPotential μ K z+γ):=by
  classical
  let G(z:ℂ):ℝ:=jwExteriorPotential μ K z+γ
  let F:=jwFlattenGreen G P c
  have hClosed:∀i,IsClosed (P i):=fun i=>(hP i).isClosed
  have hKout:∀z∉⋃i,P i,z∉K:=fun z hz hk=>hz (iUnion_mono (fun _=>interior_subset) (hCover hk))
  have hC:Continuous F:=jwFlattenGreen_continuous hClosed hDisj (by
    intro z hz
    have hzK:z∉K:=fun h=>hz (hCover h)
    exact (jwExteriorGreen_harmonicAt μ hK hzK γ).1.continuousAt.continuousWithinAt) hFront
  have hPr:=jwFlattenGreen_proper μ hK hMass γ hP hC
  have hPlateau(i:ι)(z:ℂ)(hz:z∈P i):F z=c i:=jwFlattenGreen_on hDisj hz
  have hAeq(i:ι):F (a i)=c i:=hPlateau i (a i) (hA i)
  have hBirth:∀i,Disjoint (P i) (closure (jwStrictSublevel F (F (a i)))):=by
    intro i
    rw [hAeq]
    exact jwFlattenGreen_birth hDisj hO hSub hOther hCollar i
  obtain ⟨R,hR,hRbound⟩:=hK.isBounded.exists_pos_norm_lt
  have hRad:∀z∈K,‖z‖≤R:=fun z hz=>(hRbound z hz).le
  have hAllOrder(z:ℂ)(hz:z∉⋃i,P i):∃m:ℕ,analyticOrderAt (jwCauchy μ K) z=m:=
    jwGreen_finite_order_everywhere μ hK hMass hConn hR.le hRad (hKout z hz)
  have hDescent:∀z∉⋃i,P i,z∈closure (jwStrictSublevel F (F z)):=by
    intro z hz
    obtain ⟨m,hm⟩:=hAllOrder z hz
    obtain ⟨b,hb,e,hMem,hZero,hEq⟩:=jwFlattenGreen_chart μ hK γ hClosed hCover hz hm
    exact jw_monomial_local_descent hb (Nat.succ_pos m) e hMem hZero hEq
  have hMin:∀y:ℂ,IsLocalMin F y→∃i:ι,∃Q:Set ℂ,
      IsPreconnected Q∧y∈Q∧a i∈Q∧∀z∈Q,F z=F y:=by
    intro y hy
    by_cases h:y∈⋃i,P i
    · obtain ⟨i,hi⟩:=mem_iUnion.mp h
      exact ⟨i,P i,(hPconn i).isPreconnected,hi,hA i,fun z hz=>(hPlateau i z hz).trans (hPlateau i y hi).symm⟩
    · have hCl:=hDescent y h
      have hLoc:{z|F y≤F z}∈𝓝 y:=hy
      obtain ⟨z,hz⟩:=mem_closure_iff_nhds.mp hCl _ hLoc
      have hz1:F y≤F z:=hz.1
      have hz2:F z<F y:=hz.2
      exact False.elim ((not_lt_of_ge hz1) hz2)
  have hFin:=jw_actual_exterior_critical_finite μ hK hMass hConn P hCover
  let Z:=hFin.toFinset
  have hZ(z:ℂ):z∈Z↔z∉(⋃i,P i)∧jwCauchy μ K z=0:=by simp [Z]
  have hOrd(z:ℂ)(hz:z∈Z):∃m:ℕ,0<m∧analyticOrderAt (jwCauchy μ K) z=m:=by
    obtain ⟨m,hm,hEq,_⟩:=jwCauchy_critical_finite_order μ hK hMass hConn hR.le hRad
      (hKout z ((hZ z).mp hz).1) ((hZ z).mp hz).2
    exact ⟨m,hm,hEq⟩
  let m(z:ℂ):ℕ:=if h:z∈Z then Classical.choose (hOrd z h) else 0
  have hm(z:ℂ)(hz:z∈Z):0<m z∧analyticOrderAt (jwCauchy μ K) z=m z:=by
    simp only [m,dif_pos hz]
    exact Classical.choose_spec (hOrd z hz)
  let p:Z→ℂ:=Subtype.val
  have hRegular:∀z∉⋃i,P i,(∀j:Z,z≠p j)→jwLowerSectorCertificate F z 1:=by
    intro z hz hNo
    have hzNe:jwCauchy μ K z≠0:=fun h=>hNo ⟨z,(hZ z).mpr ⟨hz,h⟩⟩ rfl
    have hOrder:analyticOrderAt (jwCauchy μ K) z=(0:ℕ):=
      (jwCauchy_analyticOn_exterior μ hK z (hKout z hz)).analyticOrderAt_eq_zero.mpr hzNe
    obtain ⟨b,hb,e,hMem,hZero,hEq⟩:=jwFlattenGreen_chart μ hK γ hClosed hCover hz hOrder
    exact jw_monomial_local_certificate hb (by norm_num) e hMem hZero hEq
  have hCrit:∀j:Z,jwLowerSectorCertificate F (p j) (m (p j)+1):=by
    intro j
    have hz:(p j)∉⋃i,P i:=((hZ (p j)).mp j.property).1
    obtain ⟨b,hb,e,hMem,hZero,hEq⟩:=jwFlattenGreen_chart μ hK γ hClosed hCover hz (hm _ j.property).2
    exact jw_monomial_local_certificate hb (Nat.succ_pos _) e hMem hZero hEq
  have hEqCrit:∀j:Z,F (p j)=G (p j):=fun j=>jwFlattenGreen_off ((hZ (p j)).mp j.property).1
  have hCP:∀j:Z,0≤F (p j):=fun j=>by rw [hEqCrit];exact hNonneg _ (hKout _ ((hZ (p j)).mp j.property).1)
  have hPos:∀i,0≤F (a i):=fun i=>by rw [hAeq];exact hHeight i
  have hBudget:=jw_weighted_critical_merge F hC hPr a P p (m∘p) root hPos hA hClosed
    (fun i z hz=>(hPlateau i z hz).trans (hAeq i).symm) hDisj hBirth hMin hDescent hRegular hCrit hCP
  refine ⟨Z,m,hZ,hm,?_⟩
  simp_rw [hAeq,hEqCrit,Function.comp_apply] at hBudget
  change (∑i,c i)-c root≤∑z∈Z,(m z:ℝ)*G z
  rw [←Finset.sum_attach Z]
  exact hBudget

#print axioms jw_actual_exterior_critical_finite
#print axioms jw_actual_Green_weighted_critical
end Caloric.Actual
