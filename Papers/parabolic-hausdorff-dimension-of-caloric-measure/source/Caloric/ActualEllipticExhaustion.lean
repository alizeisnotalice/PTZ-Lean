import Caloric.ActualEllipticExitCore
import Caloric.ActualInteriorExhaustion

/-! Distance exhaustion in the actual Euclidean spatial topology.
No regularity assumption on any inner boundary; the first times
converge along the same continuous Wiener path. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

def ellipticInner {n:ℕ}(D:Set (Spatial n))(j:ℕ):Set (Spatial n):=
  {x|interiorScale j < infDist x Dᶜ}

theorem ellipticInner_open {n:ℕ}(D:Set (Spatial n))(j:ℕ):
    IsOpen (ellipticInner D j):=isOpen_lt continuous_const (continuous_infDist_pt _)

theorem ellipticInner_mono {n:ℕ}(D:Set (Spatial n)):Monotone (ellipticInner D):=by
  intro i j hij x hx
  change interiorScale i < infDist x Dᶜ at hx
  change interiorScale j < infDist x Dᶜ
  apply lt_of_le_of_lt _ hx
  unfold interiorScale
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hij

theorem ellipticInner_closure_subset {n:ℕ}(D:Set (Spatial n))(j:ℕ):
    closure (ellipticInner D j)⊆D:=by
  have hC:IsClosed {x:Spatial n|interiorScale j ≤ infDist x Dᶜ}:=
    isClosed_le continuous_const (continuous_infDist_pt _)
  have hS:ellipticInner D j⊆{x:Spatial n|interiorScale j ≤ infDist x Dᶜ}:=
    fun x hx=>by
      change interiorScale j ≤ infDist x Dᶜ
      exact le_of_lt (show interiorScale j < infDist x Dᶜ from hx)
  intro x hx
  by_contra hOut
  have hL:=closure_minimal hS hC hx
  change interiorScale j ≤ infDist x Dᶜ at hL
  rw [infDist_zero_of_mem hOut] at hL
  exact (not_le_of_gt (interiorScale_pos j)) hL

theorem ellipticInner_subset {n:ℕ}(D:Set (Spatial n))(j:ℕ):ellipticInner D j⊆D:=
  subset_closure.trans (ellipticInner_closure_subset D j)

theorem ellipticInner_compactClosure {n:ℕ}{D:Set (Spatial n)}
    (hB:Bornology.IsBounded D)(j:ℕ):IsCompact (closure (ellipticInner D j)):=
  (hB.subset (ellipticInner_subset D j)).isCompact_closure

theorem ellipticInner_union {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)(hC:Dᶜ.Nonempty):
    (⋃j,ellipticInner D j)=D:=by
  apply Subset.antisymm (iUnion_subset (ellipticInner_subset D)) _
  intro x hx
  have hpos:= (hD.isClosed_compl.notMem_iff_infDist_pos hC).mp
    (show x∉Dᶜ from by simpa using hx)
  obtain ⟨j,hj⟩:∃j,interiorScale j < infDist x Dᶜ:=
    (interiorScale_tendsto.eventually_lt_const hpos).exists
  exact mem_iUnion.mpr ⟨j,hj⟩

theorem ellipticInner_exitTime_sup {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(x:Spatial n)(p:SpatialPath n):
    harmonicExitTime D x p=⨆j,harmonicExitTime (ellipticInner D j) x p:=by
  have hU:harmonicCylinder D=⋃j,harmonicCylinder (ellipticInner D j):=by
    unfold harmonicCylinder
    rw [←Set.preimage_iUnion,ellipticInner_union hD hC]
  unfold harmonicExitTime
  rw [hU]
  exact actual_exitTime_iUnion_mono _ (fun j=>harmonicCylinder_open (ellipticInner_open D j))
    (fun i j hij z hz=> (ellipticInner_mono D hij) (show z.1∈ellipticInner D i from hz)) (harmonicPole x) p

theorem ellipticInner_exitPoint_tendsto {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(x:Spatial n)(p:SpatialPath n)
    (ht:harmonicExitTime D x p≠⊤):
    Tendsto (fun j=>harmonicExitPoint (ellipticInner D j) x p) atTop
      (𝓝 (harmonicExitPoint D x p)):=by
  have hM:Monotone (fun j=>harmonicExitTime (ellipticInner D j) x p):=by
    intro i j hij
    exact exitTime_mono_domain (harmonicCylinder_open (ellipticInner_open D i))
      (harmonicCylinder_open (ellipticInner_open D j))
      (fun z hz=> (ellipticInner_mono D hij) (show z.1∈ellipticInner D i from hz)) (harmonicPole x) p
  have hSup:=tendsto_atTop_iSup hM
  rw [←ellipticInner_exitTime_sup hD hC x p] at hSup
  have hTime: Tendsto (fun j=>(harmonicExitTime (ellipticInner D j) x p).toNNReal)
      atTop (𝓝 (harmonicExitTime D x p).toNNReal):=
    (ENNReal.tendsto_toNNReal ht).comp hSup
  simp_rw [harmonicExitPoint_formula]
  exact (continuous_const.add (p.continuous.const_smul (√(2:ℝ)))).continuousAt.tendsto.comp hTime

theorem ellipticExitTest_eq_path {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(x:Spatial n)(f:Spatial n→ᵇℝ):
    (∫y,f y∂harmonicMeasure D x)=∫p:SpatialPath n,f (harmonicExitPoint D x p)∂wienerMeasure n:=by
  rw [harmonicMeasure,Measure.restrict_eq_self_of_ae_mem (ellipticExitTime_finite_all hn hD hB x),
    integral_map (harmonicExitPoint_measurable hD x).aemeasurable f.continuous.measurable.aestronglyMeasurable]

theorem ellipticInner_exitTest_tendsto {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)(x:Spatial n)(f:Spatial n→ᵇℝ):
    Tendsto (fun j=>∫y,f y∂harmonicMeasure (ellipticInner D j) x) atTop
      (𝓝 (∫y,f y∂harmonicMeasure D x)):=by
  rw [ellipticExitTest_eq_path hn hD hB x f]
  simp_rw [fun j=>ellipticExitTest_eq_path hn (ellipticInner_open D j)
    (hB.subset (ellipticInner_subset D j)) x f]
  apply tendsto_integral_of_dominated_convergence (fun _=>‖f‖)
  · intro j
    exact (f.continuous.measurable.comp
      (harmonicExitPoint_measurable (ellipticInner_open D j) x)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ fun p=>f.norm_coe_le_norm _
  · filter_upwards [ellipticExitTime_finite_all hn hD hB x] with p hp
    exact f.continuous.continuousAt.tendsto.comp (ellipticInner_exitPoint_tendsto hD hC x p hp)

#print axioms ellipticInner_closure_subset
#print axioms ellipticInner_exitTime_sup
#print axioms ellipticInner_exitTest_tendsto
end Caloric.Actual
