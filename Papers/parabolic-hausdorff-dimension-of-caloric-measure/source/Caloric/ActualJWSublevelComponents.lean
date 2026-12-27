import Caloric.ActualJWCriticalSectors
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.LocalExtr

/-! Actual compact sublevel component and local incidence bounds.
Every proper strict-sublevel component has a local minimizer.
When minimizers lie on connected constant-height plateaus it
contains a plateau anchor. A finite lower-sector cover bounds the
number of distinct lower component closures incident to any
given point, with no global winding premise. Source-only. -/
noncomputable section
open scoped Topology Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
set_option maxHeartbeats 2200000

def jwStrictSublevel (G:ℂ→ℝ)(t:ℝ):Set ℂ:={z|G z<t}

theorem jw_component_closure_inter_open {U:Set ℂ}(hU:IsOpen U){x:ℂ}:
    closure (connectedComponentIn U x)∩U⊆connectedComponentIn U x:=by
  intro y hy
  let V:=connectedComponentIn U y
  have hV:IsOpen V:=hU.connectedComponentIn
  have hyV:y∈V:=mem_connectedComponentIn hy.2
  obtain ⟨z,hz⟩:=mem_closure_iff_nhds.mp hy.1 V (hV.mem_nhds hyV)
  have hEq:connectedComponentIn U x=V:=
    (connectedComponentIn_eq hz.2).trans (connectedComponentIn_eq hz.1).symm
  rw [hEq]
  exact hyV

theorem jw_proper_sublevel_local_min {G:ℂ→ℝ}(hG:Continuous G)
    {t:ℝ}(hComp:IsCompact {z|G z≤t}){x:ℂ}(hx:G x<t):
    ∃y∈connectedComponentIn (jwStrictSublevel G t) x,IsLocalMin G y:=by
  let U:=jwStrictSublevel G t
  let C:=connectedComponentIn U x
  have hU:IsOpen U:=isOpen_lt hG continuous_const
  have hxC:x∈C:=mem_connectedComponentIn hx
  have hSub:closure C⊆{z|G z≤t}:=closure_minimal
    (fun z hz=>(show G z<t from connectedComponentIn_subset U x hz).le)
    (isClosed_le hG continuous_const)
  have hK:IsCompact (closure C):=hComp.of_isClosed_subset isClosed_closure hSub
  obtain ⟨y,hy,hMin⟩:=hK.exists_isMinOn ⟨x,subset_closure hxC⟩ hG.continuousOn
  have hyU:y∈U:=(hMin (subset_closure hxC)).trans_lt hx
  have hyC:y∈C:=jw_component_closure_inter_open hU ⟨hy,hyU⟩
  have hCopen:IsOpen C:=hU.connectedComponentIn
  have hCmin:IsMinOn G C y:=fun z hz=>hMin (subset_closure hz)
  exact ⟨y,hyC,hCmin.isLocalMin (hCopen.mem_nhds hyC)⟩

/-- Precise finite-component consequence of a local minimum
classification and connected constant-height anchor plateaus. -/
theorem jw_sublevel_components_anchored {ι:Type*}[Fintype ι]
    {G:ℂ→ℝ}(hG:Continuous G)(a:ι→ℂ){t:ℝ}
    (hComp:IsCompact {z|G z≤t})
    (hMin:∀y:ℂ,IsLocalMin G y→∃i:ι,∃P:Set ℂ,
      IsPreconnected P∧y∈P∧a i∈P∧∀z∈P,G z=G y):
    jwStrictSublevel G t=⋃i,connectedComponentIn (jwStrictSublevel G t) (a i):=by
  let U:=jwStrictSublevel G t
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hLocal⟩:=jw_proper_sublevel_local_min hG hComp hx
    obtain ⟨i,P,hP,hyP,hiP,hFlat⟩:=hMin y hLocal
    have hyU:y∈U:=connectedComponentIn_subset U x hy
    have hPU:P⊆U:=fun z hz=>by change G z<t;rw [hFlat z hz];exact hyU
    have hC:P⊆connectedComponentIn U y:=hP.subset_connectedComponentIn hyP hPU
    have hA:a i∈connectedComponentIn U y:=hC hiP
    have hEq:connectedComponentIn U x=connectedComponentIn U (a i):=
      (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hA)
    exact mem_iUnion.mpr ⟨i,hEq ▸ mem_connectedComponentIn hx⟩
  · intro hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact connectedComponentIn_subset U (a i) hi

theorem jw_sublevel_closure_anchored {ι:Type*}[Fintype ι]
    {G:ℂ→ℝ}(hG:Continuous G)(a:ι→ℂ){t:ℝ}
    (hComp:IsCompact {z|G z≤t})
    (hMin:∀y:ℂ,IsLocalMin G y→∃i:ι,∃P:Set ℂ,
      IsPreconnected P∧y∈P∧a i∈P∧∀z∈P,G z=G y):
    closure (jwStrictSublevel G t)=⋃i,closure (connectedComponentIn (jwStrictSublevel G t) (a i)):=by
  exact (congrArg closure (jw_sublevel_components_anchored hG a hComp hMin)).trans
    (closure_iUnion_of_finite _)

/-- Number of DISTINCT component closures incident at p is at most
the number of local preconnected lower sectors. Components are
actual sets, not duplicated anchor labels. -/
theorem jw_local_component_incidence {U N:Set ℂ}{p:ℂ}
    (hN:N∈𝓝 p)(T:Finset ℂ)(S:ℂ→Set ℂ)
    (hSC:∀q∈T,IsPreconnected (S q))(hCover:N∩U=⋃q∈T,S q)
    (F:Finset (Set ℂ))(hF:∀C∈F,∃x∈U,C=connectedComponentIn U x):
    (F.filter (fun C=>p∈closure C)).card≤T.card:=by
  let A:=F.filter (fun C=>p∈closure C)
  have hSec(C:Set ℂ)(hC:C∈A):∃q∈T,(S q).Nonempty∧S q⊆C:=by
    have hCA:=Finset.mem_filter.mp hC
    obtain ⟨x,hx,rfl⟩:=hF C hCA.1
    obtain ⟨y,hy⟩:=mem_closure_iff_nhds.mp hCA.2 N hN
    have hyU:y∈U:=connectedComponentIn_subset U x hy.2
    have hyS:y∈⋃q∈T,S q:=hCover ▸ ⟨hy.1,hyU⟩
    obtain ⟨q,hq⟩:=mem_iUnion.mp hyS
    obtain ⟨hqT,hyq⟩:=mem_iUnion.mp hq
    have hSU:S q⊆U:=by
      intro z hz
      have hIn:z∈⋃q∈T,S q:=mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqT,hz⟩⟩
      rw [←hCover] at hIn
      exact hIn.2
    have hEq:=connectedComponentIn_eq hy.2
    exact ⟨q,hqT,⟨y,hyq⟩,(hEq.symm ▸ (hSC q hqT).subset_connectedComponentIn hyq hSU)⟩
  let f(C:Set ℂ):ℂ:=if h:C∈A then Classical.choose (hSec C h) else 0
  have hf(C:Set ℂ)(hC:C∈A):
      f C∈T∧(S (f C)).Nonempty∧S (f C)⊆C:=by
    simp only [f,dif_pos hC]
    exact Classical.choose_spec (hSec C hC)
  apply Finset.card_le_card_of_injOn f (fun C hC=>(hf C hC).1)
  intro C hC D hD he
  obtain ⟨y,hy⟩:=(hf C hC).2.1
  have hyC: y∈C:=(hf C hC).2.2 hy
  have hyD:y∈D:=(hf D hD).2.2 (he ▸ hy)
  obtain ⟨x,hx,rfl⟩:=hF C (Finset.mem_filter.mp hC).1
  obtain ⟨z,hz,rfl⟩:=hF D (Finset.mem_filter.mp hD).1
  exact (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyD).symm

/-- Actual Green lower-level incidence at regular and critical
points. At order zero at most one lower component closure can
touch the point; at order m the bound is m+1. -/
theorem jw_actual_Green_incident_components (μ:Measure ℂ)[MeasureTheory.IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ){ξ:ℂ}(hξ:ξ∉K){m:ℕ}
    (hm:analyticOrderAt (jwCauchy μ K) ξ=m)
    (F:Finset (Set ℂ))
    (hF:∀C∈F,∃x∈{z|jwExteriorPotential μ K z+γ<jwExteriorPotential μ K ξ+γ},
      C=connectedComponentIn {z|jwExteriorPotential μ K z+γ<jwExteriorPotential μ K ξ+γ} x):
    (F.filter (fun C=>ξ∈closure C)).card≤m+1:=by
  obtain ⟨N,hN,_,T,S,hCard,hSC,hCover⟩:=jw_actual_Green_local_sector_cover μ hK γ hξ hm
  exact (jw_local_component_incidence hN T S hSC hCover F hF).trans hCard

#print axioms jw_proper_sublevel_local_min
#print axioms jw_sublevel_closure_anchored
#print axioms jw_local_component_incidence
#print axioms jw_actual_Green_incident_components
end Caloric.Actual
