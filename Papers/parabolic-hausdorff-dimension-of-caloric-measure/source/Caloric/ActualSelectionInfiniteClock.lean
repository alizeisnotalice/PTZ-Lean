import Caloric.ActualRenewalTailContact
import Caloric.ActualRenewalReflection
import Caloric.ActualLiteralPropositionTwoRows
import Mathlib.Probability.ProductMeasure

/-! The common probability space of all actual infinite clocks.
The finite-stage product laws are its literal marginals. The
infinite physical target is exactly the intersection of the finite
closed targets and hence its true first exit is the increasing
limit of the finite-stage actual first exits. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def renewalFinitePrefix (n:ℕ)(w:IndependentRenewalClocks):RenewalFamily n:=fun i=>w i.val

lemma renewalFinitePrefix_measurable (n:ℕ):Measurable (renewalFinitePrefix n):=
  measurable_pi_iff.mpr (fun i=>measurable_pi_apply i.val)

theorem renewalFinitePrefix_law (n:ℕ):
    Measure.map (renewalFinitePrefix n) independentRenewalClockMeasure=renewalEnvironment n:=by
  let I:=Finset.range n
  let e:Fin n≃I:=Fin.equivSubtype.trans (Equiv.subtypeEquivRight (fun j=>by simp [I]))
  let P:IndependentRenewalClocks→(I→RenewalPhase):=I.restrict
  let Q:(I→RenewalPhase)≃ᵐ RenewalFamily n:=MeasurableEquiv.piCongrLeft (fun _:Fin n=>RenewalPhase) e.symm
  have hP:Measurable P:=measurable_restrict _
  have he:renewalFinitePrefix n=Q∘P:=by
    funext w j
    change w j.val=(Q (P w)) j
    rw [show Q=MeasurableEquiv.piCongrLeft (fun _:Fin n=>RenewalPhase) e.symm from rfl]
    rfl
  rw [he,←Measure.map_map Q.measurable hP,independentRenewalClockMeasure,
    Measure.infinitePi_map_restrict,renewalEnvironment]
  exact Measure.pi_map_piCongrLeft e.symm (fun _:Fin n=>renewalClockMeasure)

def renewalInfiniteDomain (B:ℕ)(a:ℝ≥0)(w:IndependentRenewalClocks)(C:Set (Spatial 1)):Set (SpaceTime 1):=
  (compactAbsorbingTarget C B a (renewalPhysicalOnsets B a w) none)ᶜ

theorem renewalInfiniteDomain_open (B:ℕ)(a:ℝ≥0)(w:IndependentRenewalClocks){C:Set (Spatial 1)}(hC:IsClosed C):
    IsOpen (renewalInfiniteDomain B a w C):=(compactAbsorbingTarget_closed hC _ _ _ _).isOpen_compl

lemma renewalListDomain_mono {B:ℕ}{a:ℝ≥0}{w:IndependentRenewalClocks}{C:Set (Spatial 1)}:
    Monotone (renewalListDomain B a w C):=by
  intro n m hnm z hz hz'
  exact hz ⟨hz'.1,fun i hi=>hz'.2 i (hi.trans_le hnm)⟩

theorem renewalInfiniteDomain_union (B:ℕ)(a:ℝ≥0)(w:IndependentRenewalClocks)(C:Set (Spatial 1)):
    renewalInfiniteDomain B a w C=⋃n:ℕ,renewalListDomain B a w C n:=by
  ext z
  constructor
  · intro hz
    by_contra H
    have hN:∀n,z∉renewalListDomain B a w C n:=by
      intro n hh;exact H (mem_iUnion.mpr ⟨n,hh⟩)
    have hC: z.1∈C:=((show z∈compactAbsorbingTarget C B a (renewalPhysicalOnsets B a w) (some 0) from by
      simpa only [renewalListDomain,not_not,Set.mem_compl_iff] using hN 0)).1
    apply hz
    refine ⟨hC,?_⟩
    intro k _
    have hk:z∈compactAbsorbingTarget C B a (renewalPhysicalOnsets B a w) (some (k+1)):=by
      simpa only [renewalListDomain,not_not,Set.mem_compl_iff] using hN (k+1)
    exact hk.2 k (Nat.lt_succ_self k)
  · intro hz
    obtain ⟨n,hn⟩:=mem_iUnion.mp hz
    intro h
    exact hn ⟨h.1,fun i _=>h.2 i trivial⟩

/-- General first exit from an increasing sequence of open sets,
on a SINGLE continuous path, in either physical time orientation.
No appeal to a separately postulated finite-stage convergence. -/
theorem actual_exitTime_iUnion_mono {n:ℕ}{c:Clock}(U:ℕ→Set (SpaceTime n))
    (hU:∀j,IsOpen (U j))(hMono:Monotone U)(z:SpaceTime n)(p:SpatialPath n):
    exitTime c (⋃j,U j) z p=⨆j,exitTime c (U j) z p:=by
  let t(j:ℕ):ℝ≥0∞:=exitTime c (U j) z p
  let T:ℝ≥0∞:=⨆j,t j
  have hO:IsOpen (⋃j,U j):=isOpen_iUnion hU
  have ht:Monotone t:=fun i j hij=>actual_exitTime_domain_mono (hU i) (hU j) (hMono hij) z p
  have hLe:T≤exitTime c (⋃j,U j) z p:=iSup_le (fun j=>actual_exitTime_domain_mono
    (hU j) hO (subset_iUnion U j) z p)
  apply le_antisymm _ hLe
  by_cases hT:T=⊤
  · rw [hT];exact le_top
  · have htFin(j:ℕ):t j≠⊤:=ne_top_of_le_ne_top hT (le_iSup t j)
    have hTend:Tendsto (fun j=>(t j).toNNReal) atTop (𝓝 T.toNNReal):=
      (ENNReal.tendsto_toNNReal hT).comp (tendsto_atTop_iSup ht)
    have hPath:Tendsto (fun j=>trajectory c z p (t j).toNNReal) atTop (𝓝 (trajectory c z p T.toNNReal)):=
      (continuous_trajectory c z p).continuousAt.tendsto.comp hTend
    have hHit:trajectory c z p T.toNNReal∉⋃j,U j:=by
      intro hm
      obtain ⟨m,hm⟩:=mem_iUnion.mp hm
      have hAE:∀ᶠ j in atTop,trajectory c z p (t j).toNNReal∈(U m)ᶜ:=by
        filter_upwards [eventually_ge_atTop m] with j hj
        intro hIn
        exact (exitTime_isLeast (hU j) (htFin j)).1 (hMono hj hIn)
      exact ((hU m).isClosed_compl.mem_of_tendsto hPath hAE) hm
    have he:= (exitTime_le_iff_hit hO z p T.toNNReal).mpr ⟨T.toNNReal,le_rfl,hHit⟩
    simpa only [ENNReal.coe_toNNReal hT] using he

theorem renewalInfiniteExit_eq {B:ℕ}{a:ℝ≥0}{w:IndependentRenewalClocks}{C:Set (Spatial 1)}
    (hC:IsClosed C)(c:Clock)(z:SpaceTime 1)(p:SpatialPath 1):
    exitTime c (renewalInfiniteDomain B a w C) z p=
      ⨆n,exitTime c (renewalListDomain B a w C n) z p:=by
  rw [renewalInfiniteDomain_union]
  exact actual_exitTime_iUnion_mono _ (renewalListDomain_open _ _ _ hC) renewalListDomain_mono z p

theorem renewalInfiniteExit_finite_ae {K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(w:IndependentRenewalClocks)
    (c:Clock)(z:SpaceTime 1):
    ∀ᵐp∂wienerMeasure 1,exitTime c (renewalInfiniteDomain (2*K) a w C) z p≠⊤:=by
  exact actual_literal_anchor_finite_ae hK c ha _ (renewalPhysicalOnsets_sep (by omega) ha w) hC hCn none z

end Caloric.Actual
