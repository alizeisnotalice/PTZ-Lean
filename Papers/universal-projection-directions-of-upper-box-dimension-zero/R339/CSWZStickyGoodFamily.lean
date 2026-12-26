import R339.CSWZStickyEndpoint
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma finiteMass_sdiff_lower {I:Type*}{F G:Finset I}{w:I → ℝ}(hW:∀i∈F∪G,0 ≤ w i):
    finiteMass F w-finiteMass G w ≤ finiteMass (F\G) w:=by
  have hSub:F∩G⊆G:=Finset.inter_subset_right
  have H1:finiteMass (F∩G) w ≤ finiteMass G w:=finiteMass_mono hSub (fun i hi=> hW i (Finset.mem_union_right _ hi))
  have H2:finiteMass (F\G) w+finiteMass (F∩G) w=finiteMass F w:=by
    unfold finiteMass
    have hE:(F\G)∪(F∩G)=F:=by ext i;by_cases h:i∈G  <;>  simp [h]
    have hDisj:Disjoint (F\G) (F∩G):=by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
    rw [←Finset.sum_union hDisj,hE]
  linarith only [H1,H2]

lemma weighted_tail_mass {I:Type*}(F:Finset I)(w f:I → ℝ)(hW:∀i∈F,0 ≤ w i)(hF:∀i∈F,0 ≤ f i)
    (a:ℝ)(ha:0 < a):
    a*finiteMass (F.filter fun i=> a < f i) w ≤ ∑i∈F,w i*f i:=by
  unfold finiteMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑i∈F.filter (fun i=> a < f i),w i*f i:=Finset.sum_le_sum fun i hi=> by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le (hW i (Finset.mem_filter.mp hi).1)
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=> mul_nonneg (hW i hi) (hF i hi))

/-- Bad local high sets are removed without independent selection
or cardinal approximations. The returned family retains positive
original direction mass and each true high/low point set has mass. -/
theorem sticky_good_direction_family {I X:Type*}(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)(hMass:∑i∈F,ν i=1)
    (P:Finset X)(μ:X → ℝ)(hμ:∀x∈P,0 ≤ μ x)(A Bad:I → Finset X)(hA:∀i∈F,A i⊆P)(hBad:∀i∈F,Bad i⊆P)
    (a B:ℝ)(ha:0 < a)(hB:0 < B)(hP:finiteMass P μ ≤ B)
    (hGlobal:a ≤ ∑i∈F,ν i*finiteMass (A i) μ)(hLocal:(∑i∈F,ν i*finiteMass (Bad i) μ) ≤ a^2/(16*B)):
    ∃T⊆F,a/(4*B) ≤ finiteMass T ν∧∀i∈T,a/4 ≤ finiteMass (A i\Bad i) μ:=by
  let f:=fun i=> finiteMass (A i) μ
  let ℓ:=fun i=> finiteMass (Bad i) μ
  let U:=F.filter fun i=> a/2 ≤ f i
  let V:=F.filter fun i=> a/4 < ℓ i
  let T:=U\V
  have hU:U⊆F:=Finset.filter_subset _ _
  have hV:V⊆F:=Finset.filter_subset _ _
  have hPop:a/(2*B) ≤ finiteMass U ν:=weighted_popular_threshold F ν f hν hMass a B ha hB hGlobal
    (fun i hi=> (finiteMass_mono (hA i hi) hμ).trans hP)
  have hTail:=weighted_tail_mass F ν ℓ hν (fun i hi=> finiteMass_nonneg _ _ (fun x hx=> hμ x (hBad i hi hx))) (a/4) (by linarith)
  have hVmass:finiteMass V ν ≤ a/(4*B):=by
    have H: (a/4)*finiteMass V ν ≤ a^2/(16*B):=hTail.trans hLocal
    apply (mul_le_mul_left (show 0 < a/4 by linarith)).mp
    refine H.trans_eq ?_
    field_simp [hB.ne']  <;>  ring
  refine ⟨T,(Finset.sdiff_subset).trans hU,?_,?_⟩
  · have H:=finiteMass_sdiff_lower (F:=U) (G:=V) (w:=ν)
      (fun i hi=> hν i (by rcases Finset.mem_union.mp hi with hi|hi;exact hU hi;exact hV hi))
    linarith only [H,hPop,hVmass, show a/(2*B)=2*(a/(4*B)) by ring]
  · intro i hi
    obtain ⟨hiU,hiV⟩:=Finset.mem_sdiff.mp hi
    have hiF:=hU hiU
    have hHi:a/2 ≤ f i:=(Finset.mem_filter.mp hiU).2
    have hLo:ℓ i ≤ a/4:=by
      by_contra! H
      exact hiV (Finset.mem_filter.mpr ⟨hiF,H⟩)
    have HL:=finiteMass_sdiff_lower (F:=A i) (G:=Bad i) (w:=μ)
      (fun x hx=> hμ x (by rcases Finset.mem_union.mp hx with hx|hx;exact hA i hiF hx;exact hBad i hiF hx))
    change f i-ℓ i ≤ _ at HL
    linarith only [hHi,hLo,HL]

lemma finiteMass_cluster_partition {I J:Type*}(F:Finset I)(label:I → J)(ν:I → ℝ):
    ∑v∈F.image label,clusterMass F label ν v=finiteMass F ν:=by
  unfold clusterMass clusterFiber finiteMass
  exact Finset.sum_fiberwise_of_maps_to (fun i hi=> Finset.mem_image_of_mem _ hi) ν

/-- A positive-mass good actual coarse direction cluster exists
from the explicit bad-cluster mass bound. No lower bound on any
individual coarse cell probability is imposed. -/
theorem sticky_select_good_cluster {I:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (s C C':ℝ)(hC:0 ≤ C)(hC':0 < C')(hSpread:WeightedIndexedLiteralSpread j cells F ν s C)
    (hMass:(8:ℝ)^(k*m)*(j+2)*(C/C') < finiteMass F ν):
    let label:=fun i=> gridIndex (dyScale n) (center i)
    ∃v∈F.image label,0 < clusterMass F label ν v∧RestrictedSpreadAt j n cells F label ν v s C':=by
  classical
  let label:=fun i=> gridIndex (dyScale n) (center i)
  let U:=F.image label
  let V:=U.filter fun v=> ¬RestrictedSpreadAt j n cells F label ν v s C'
  let T:=U.filter fun v=> RestrictedSpreadAt j n cells F label ν v s C'
  have hB:=weighted_bad_coarse_mass hn center cells F ν hν hCells hCell s C C' hC hC' hSpread
  have hTot0:=finiteMass_cluster_partition F label ν
  have hDE:(fun x y:Actual.Lattice (k*m)=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Actual.Lattice (k*m))) := Subsingleton.elim _ _
  rw [hDE] at hTot0
  have hTot:∑v∈U,clusterMass F label ν v=finiteMass F ν:=hTot0
  have hSplit:∑v∈U,clusterMass F label ν v=(∑v∈T,clusterMass F label ν v)+(∑v∈V,clusterMass F label ν v):=by
    rw [←Finset.sum_filter_add_sum_filter_not (s:=U) (p:=fun v=> RestrictedSpreadAt j n cells F label ν v s C')]
  have hPos:0 < ∑v∈T,clusterMass F label ν v:=by
    change ∑v∈V,clusterMass F label ν v ≤ _ at hB
    linarith only [hB,hMass,hTot,hSplit]
  have hEx:∃v∈T,0 < clusterMass F label ν v:=by
    by_cases H:∃v∈T,0<clusterMass F label ν v
    · exact H
    · exfalso
      push_neg at H
      exact hPos.not_le (Finset.sum_nonpos H)
  obtain ⟨v,hv,hvM⟩:=hEx
  exact ⟨v,(Finset.mem_filter.mp hv).1,hvM,(Finset.mem_filter.mp hv).2⟩

end
end R339.CSWZ
