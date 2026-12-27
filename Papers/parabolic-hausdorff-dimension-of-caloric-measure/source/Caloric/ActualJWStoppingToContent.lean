import Caloric.ActualJWFiniteContentPooling
import Caloric.ActualJWStoppingArithmetic

/-! Jones--Wolff pp140,143 stopping output receiver.
Heavy-square cover, Type-I retained original subsets and Type-II
omitted actual mass are separate pieces. Actual measure/content and
real finite sums are kept in the interface; all local domain-change,
modified mass, capacity-content and Green-flux inputs remain
explicit mathematical obligations for the other verified modules.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Finset Metric Caloric.JWFrostman Real
set_option maxHeartbeats 1200000

private theorem jw_content_finite_union_with_slack {X J:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    [Fintype J]{s:ℝ}(hs:0<s)(A:J→Set X)(q:J→ℝ)
    (hq:∀j,0≤q j)(hBound:∀j,jwHausdorffContent s (A j)≤ENNReal.ofReal (q j))
    {η:ℝ}(hη:0<η):
    jwHausdorffContent s (⋃j,A j)≤ENNReal.ofReal ((∑j:J,q j)+η):=by
  let d:ℝ:=η/((Fintype.card J:ℝ)+1)
  have hd:0<d:=by unfold d;positivity
  have hQ(j:J):jwHausdorffContent s (A j)<ENNReal.ofReal (q j+d):=
    (hBound j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hq j)).2 (by linarith))
  have hSum:=jw_content_finite_union_bound hs A (fun j=>ENNReal.ofReal (q j+d)) hQ
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>add_nonneg (hq j) hd.le)] at hSum
  apply hSum.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard:0≤(Fintype.card J:ℝ):=Nat.cast_nonneg _
  have hD:(Fintype.card J:ℝ)*d≤η:=by
    unfold d
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  linarith

/-- Exact realized finite-set bundle from JW stopping.
The original measure μ need not be itself probability; the modified
actual weights w_H, w_I, w_II are nonnegative and separate finite
collections with mass totals at most one. The mass comparison
factor cLoss relates the discarded original closed set to the
corresponding actual modified disk weight, not to an abstract bad-set
hypothesis on the final global carrier. -/
theorem jw_stopping_output_content {X I:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X)(E:Set X)(hFull:μ Eᶜ=0)
    (H U V:Finset I)(A P:I→Set X)
    (hA:∀i∈H,MeasurableSet (A i))(hP:∀i∈U,MeasurableSet (P i))
    (hCover:E⊆(⋃i∈H,A i)∪(⋃i∈U,P i)∪(⋃i∈V,P i))
    (ℓ r w flux:I→ℝ)
    {ρ e s C B M c cLoss D η:ℝ}
    (hρ:0<ρ)(hρ1:ρ<1)(he:0<e)(hs:1+e≤s)(hC:0≤C)(hB:0≤B)
    (hM:0<M)(hc:0<c)(hLoss:0≤cLoss)(hη:0<η)
    (hℓ:∀i∈H,0≤ℓ i∧ℓ i≤1)(hH:∀i∈H,c*M*ℓ i≤w i)
    (hHm:∑i∈H,w i≤1)
    (hHdiam:∀i∈H,ediam (A i)≤ENNReal.ofReal (B*ℓ i))
    (hr:∀i∈U,0≤r i∧r i≤ρ)
    (hI:∀i∈U,r i*ρ^(e/2)≤w i)
    (hIm:∑i∈U,w i≤1)
    (hIcontent:∀i∈U,jwHausdorffContent s (P i)≤ENNReal.ofReal (C*(r i)^(1+e)))
    (hV:∀i∈V,0≤w i)
    (hVmass:∀i∈V,μ (P i)≤ENNReal.ofReal (cLoss*w i))
    (hVflux:∀i∈V,(e/2)*Real.log (1/ρ)*w i≤flux i)
    (hFlux:∑i∈V,flux i≤D):
    ∃G:Set X,MeasurableSet G∧
      μ Gᶜ≤ENNReal.ofReal (cLoss*(2*D/(e*Real.log (1/ρ))))∧
      jwHausdorffContent s G≤ENNReal.ofReal
        (B^s/(c*M)+C*ρ^(e/2)+η):=by
  classical
  let G:=(⋃i∈H,A i)∪(⋃i∈U,P i)
  have hG:MeasurableSet G:=
    (H.finite_toSet.measurableSet_biUnion hA).union (U.finite_toSet.measurableSet_biUnion hP)
  refine ⟨G,hG,?_,?_⟩
  · have hAE:∀ᵐx∂μ,x∈E:=ae_iff.mpr hFull
    have heq:μ Gᶜ=μ (Gᶜ∩E):=by
      apply measure_congr
      filter_upwards [hAE] with x hx
      simp [hx]
    have hSub:Gᶜ∩E⊆⋃i∈V,P i:=by
      rintro x ⟨hx,hy⟩
      rcases hCover hy with hGood|hBad
      · exact (hx hGood).elim
      · exact hBad
    rw [heq]
    have hT:=jw_typeII_mass_cost V w flux hρ hρ1 he hVflux hFlux
    calc
      _≤μ (⋃i∈V,P i):=measure_mono hSub
      _≤∑i∈V,μ (P i):=measure_biUnion_finset_le _ _
      _≤∑i∈V,ENNReal.ofReal (cLoss*w i):=Finset.sum_le_sum hVmass
      _=ENNReal.ofReal (cLoss*(∑i∈V,w i)):=by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg hLoss (hV i hi)),Finset.mul_sum]
      _≤_:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT hLoss)
  · let W:=(↥H)⊕(↥U)
    let S:W→Set X:=Sum.elim (fun i=>A i.val) (fun i=>P i.val)
    let q:W→ℝ:=Sum.elim (fun i=>(B*ℓ i.val)^s) (fun i=>C*(r i.val)^(1+e))
    have hq(j:W):0≤q j:=by
      cases j with
      | inl i=>exact Real.rpow_nonneg (mul_nonneg hB (hℓ _ i.property).1) _
      | inr i=>exact mul_nonneg hC (Real.rpow_nonneg (hr _ i.property).1 _)
    have hBound(j:W):jwHausdorffContent s (S j)≤ENNReal.ofReal (q j):=by
      cases j with
      | inl i=>
        have hpos:0≤s:=by linarith
        have hOne:=jwHausdorffContent_le_countable_cover s (A i.val)
          (fun _ : Unit=>A i.val) (fun x hx=>mem_iUnion.mpr ⟨(),hx⟩)
        rw [tsum_fintype] at hOne
        have hD:=ENNReal.rpow_le_rpow (hHdiam _ i.property) hpos
        have hPow:=ENNReal.ofReal_rpow_of_nonneg
          (x:=B*ℓ i.val) (p:=s) (mul_nonneg hB (hℓ _ i.property).1) hpos
        rw [hPow] at hD
        change jwHausdorffContent s (A i.val)≤ENNReal.ofReal ((B*ℓ i.val)^s)
        exact (by simpa using hOne : jwHausdorffContent s (A i.val)≤ediam (A i.val)^s).trans hD
      | inr i=>exact hIcontent _ i.property
    have heq:G=⋃j:W,S j:=by
      ext x
      constructor
      · intro hx
        rcases hx with hx|hx
        · obtain ⟨i,hi,hiA⟩:=mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨Sum.inl ⟨i,hi⟩,hiA⟩
        · obtain ⟨i,hi,hiP⟩:=mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨Sum.inr ⟨i,hi⟩,hiP⟩
      · intro hx
        obtain ⟨j,hj⟩:=mem_iUnion.mp hx
        cases j with
        | inl i=>exact Or.inl (mem_iUnion₂.mpr ⟨i.val,i.property,hj⟩)
        | inr i=>exact Or.inr (mem_iUnion₂.mpr ⟨i.val,i.property,hj⟩)
    have hTot:∑j:W,q j≤B^s/(c*M)+C*ρ^(e/2):=by
      simp only [W,q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      have hHs:(∑ i:↥H,(B*ℓ i.val)^s)=∑i∈H,(B*ℓ i)^s:=by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach H (fun i:I=>(B*ℓ i)^s)
      have hUs:(∑ i:↥U,C*(r i.val)^(1+e))=∑i∈U,C*(r i)^(1+e):=by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach U (fun i:I=>C*(r i)^(1+e))
      rw [hHs,hUs]
      exact add_le_add (jw_heavy_enlarged_power_cost H ℓ w hM hc hB
        (by linarith:1≤s) hℓ hH hHm)
        (jw_typeI_content_cost U r w (fun i=>C*(r i)^(1+e)) hρ he hC hr hI (fun _ _=>le_rfl) hIm)
    rw [heq]
    exact (jw_content_finite_union_with_slack (by linarith:0<s) S q hq hBound hη).trans
      (ENNReal.ofReal_le_ofReal (by linarith only [hTot]))

end Caloric.Actual
