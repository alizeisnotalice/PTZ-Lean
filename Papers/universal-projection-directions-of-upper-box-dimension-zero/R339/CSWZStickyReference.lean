import R339.CSWZStickyGoodFamily
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma same_gridIndex_dist_sharp {d:ℕ}{r:ℝ}(hr:0 < r){x y:Param d}(h:gridIndex r x=gridIndex r y):
    dist x y ≤ r:=by
  have hx:= (gridCell_iff hr x (gridIndex r x)).mpr rfl
  have hy: y∈gridCell r (gridIndex r x):=(gridCell_iff hr y (gridIndex r x)).mpr h.symm
  apply (dist_pi_le_iff hr.le).mpr
  intro i
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hy i).1,(hx i).2]⟩

/-- Actual selection of one common reference center and a normalized
small-angle direction probability whose every point-set intersection
is large. Both direction cell and weight transformation are explicit. -/
theorem sticky_actual_reference {I X:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ)(hν:∀i∈F,0 ≤ ν i)
    (hCells:∀i∈F,(cells i).Nonempty)(hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)
    (s C C':ℝ)(hC:0 ≤ C)(hC':0 < C')(hSpread:WeightedIndexedLiteralSpread j cells F ν s C)
    (hMass:(8:ℝ)^(k*m)*(j+2)*(C/C') < finiteMass F ν)
    (P:Finset X)(μ:X → ℝ)(hμ:∀p∈P,0 ≤ μ p)(Q:I → Finset X)(hQ:∀i∈F,Q i⊆P)
    (a B:ℝ)(ha:0 < a)(hB:0 < B)(hP:finiteMass P μ ≤ B)(hA:∀i∈F,a ≤ finiteMass (Q i) μ):
    ∃i0∈F,∃T⊆F,∃w:I → ℝ,T.Nonempty∧(∀i∈T,0 ≤ w i)∧(∑i∈T,w i=1)∧
      (∀i∈T,a^2/(2*B) ≤ finiteMass (Q i0∩Q i) μ)∧
      (∀i∈T,dist (center i) (center i0) ≤ dyScale n)∧
      let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • center i0)
      (∀i∈T,∀v,|f (center i) v| ≤ 1)∧
      (∀i∈T,(f '' cells i).Nonempty)∧
      (∀i∈T,∀θ∈f '' cells i,dist θ (f (center i)) ≤ dyScale (j-n))∧
      WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) T w s (C'*(2*B^2/a^2)):=by
  let label:=fun i=> gridIndex (dyScale n) (center i)
  obtain ⟨v,hv,hVm,hVsp⟩:=sticky_select_good_cluster hn center cells F ν hν hCells hCell s C C' hC hC' hSpread hMass
  let V:=clusterFiber F label v
  let M:=clusterMass F label ν v
  have hVm':0 < M:=hVm
  have hVsub:V⊆F:=fun i hi=> (mem_clusterFiber.mp hi).1
  have hVN:V.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have H:M=∑i∈V,ν i:=rfl
    rw [he,Finset.sum_empty] at H
    linarith
  let w0:=fun i=> ν i/M
  have hw0:∀i∈V,0 ≤ w0 i:=fun i hi=> div_nonneg (hν i (hVsub hi)) hVm'.le
  have hw0M:∑i∈V,w0 i=1:=by unfold w0;rw [←Finset.sum_div];change M/M=1;exact div_self hVm'.ne'
  obtain ⟨i0,hi0,T,hTV,hTM,hTI⟩:=sticky_reference_intersections V hVN w0 hw0 hw0M P μ hμ Q
    (fun i hi=> hQ i (hVsub hi)) a B ha hB hP (fun i hi=> hA i (hVsub hi))
  let N:=finiteMass T w0
  have hN:0 < N:=(by positivity:0 < a^2/(2*B^2)).trans_le hTM
  have hTN:T.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have H:N=∑i∈T,w0 i:=rfl
    rw [he,Finset.sum_empty] at H
    linarith
  let w:=fun i=> w0 i/N
  let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • center i0)
  let b:=dyScale n
  have hb:0 < b:=dyScale_pos n
  have hTsub:=hTV.trans hVsub
  have hDist:∀i∈T,dist (center i) (center i0) ≤ b:=by
    intro i hi
    have hiC:label i=v:=(mem_clusterFiber.mp (hTV hi)).2
    have hi0C:label i0=v:=(mem_clusterFiber.mp hi0).2
    exact same_gridIndex_dist_sharp hb (hiC.trans hi0C.symm)
  refine ⟨i0,hVsub hi0,T,hTsub,w,hTN,fun i hi=> div_nonneg (hw0 i (hTV hi)) hN.le,?_,hTI,hDist,?_⟩
  · unfold w
    rw [←Finset.sum_div]
    exact div_self hN.ne'
  change (∀i∈T,∀v,|f (center i) v| ≤ 1)∧(∀i∈T,(f '' cells i).Nonempty)∧
    (∀i∈T,∀θ∈f '' cells i,dist θ (f (center i)) ≤ dyScale (j-n))∧
    WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) T w s (C'*(2*B^2/a^2))
  refine ⟨?_,fun i hi=> (hCells i (hTsub hi)).image f,?_,?_⟩
  · intro i hi v
    have H:|center i v-center i0 v| ≤ b:=by simpa [Real.dist_eq] using (dist_le_pi_dist (center i) (center i0) v).trans (hDist i hi)
    have hD:b⁻¹*|center i v-center i0 v| ≤ 1:=by
      simpa only [inv_mul_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hb.le)
    change |b⁻¹*center i v+(-b⁻¹)*center i0 v| ≤ 1
    rw [show b⁻¹*center i v+(-b⁻¹)*center i0 v=b⁻¹*(center i v-center i0 v) by ring,abs_mul,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact hD
  · intro i hi θ hθ
    obtain ⟨p,hp,rfl⟩:=hθ
    unfold f
    rw [affineGridMap_dist (inv_pos.mpr hb)]
    have hE:b⁻¹*dyScale j=dyScale (j-n):=by
      change (dyScale n)⁻¹*dyScale j=_
      conv_lhs=> rw [show j=n+(j-n) by omega,dyScale_mul]
      rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
    exact (mul_le_mul_of_nonneg_left (hCell i (hTsub hi) p hp) (inv_nonneg.mpr hb.le)).trans_eq hE
  · have hW0:WeightedIndexedLiteralSpread (j-n) (fun i=> f '' cells i) V w0 s C':=
      restrictedSpread_zoom cells F label ν v s C' (-(dyScale n)⁻¹ • center i0) hn hVm hVsp
    have hW:=weighted_indexed_restrict (fun i=> f '' cells i) V T w0 s C' hTV hN hW0
    have hCN:C'/N ≤ C'*(2*B^2/a^2):=by
      apply (div_le_iff₀ hN).mpr
      have H:=mul_le_mul_of_nonneg_left hTM (show 0 ≤ C'*(2*B^2/a^2) by positivity)
      refine (le_of_eq ?_).trans H
      field_simp [ha.ne',hB.ne']  <;>  ring
    exact weightedIndexedSpread_mono_constant hCN hW

end
end R339.CSWZ
