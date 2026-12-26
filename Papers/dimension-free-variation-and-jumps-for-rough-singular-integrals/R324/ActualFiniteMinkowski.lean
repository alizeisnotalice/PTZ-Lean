import R324.ActualShortOffsetSumLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]
lemma positiveMoment_finset_sum (μ:Measure X){s:ℝ}(hs:0<s){I:Type*}(S:Finset I)
    (f:I→X→ℝ≥0∞)(hm:∀i,Measurable (f i)):
    positiveMoment μ s (fun x=>∑i∈S,f i x)≤∑i∈S,positiveMoment μ s (f i):=by
  induction S using Finset.induction_on with
  | empty=>simp [positiveMoment_zero μ hs]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (positiveMoment_add μ hs (hm i) (Finset.measurable_sum _ (fun j _=>hm j))).trans (add_le_add_left ih _)
lemma BoundedData.sum_plane {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i)):
    BoundedData volume (fun x=>∑i∈S,f i x):=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨by simpa,by simp,0,le_rfl,by simp⟩
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (hf i).add_plane ih
lemma shortAbsAmplitude_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i))(x:Plane):
    shortAbsAmplitude K R (fun y=>∑i∈S,f i y) x≤∑i∈S,shortAbsAmplitude K R (f i) x:=by
  induction S using Finset.induction_on with
  | empty=>simp [shortAbsAmplitude,circularConvolution,shiftConvolution]
  | @insert i S hi ih=>
    simp only [Finset.sum_insert hi]
    exact (shortAbsAmplitude_add hmK hK R (hf i) (BoundedData.sum_plane S f hf) x).trans (add_le_add_left ih _)
lemma finite_l2_triangle {I J:Type*}[Fintype J](S:Finset I)(f:I→J→ℝ):
    Real.sqrt (∑j: J,(∑i∈S,f i j)^2)≤∑i∈S,Real.sqrt (∑j:J,(f i j)^2):=by
  let e:= (WithLp.equiv (2:ℝ≥0∞) (J→ℝ)).symm
  have he:∀a:J→ℝ,‖e a‖=Real.sqrt (∑j:J,(a j)^2):=by
    intro a
    rw [PiLp.norm_eq_sum (by norm_num:0<(2:ℝ≥0∞).toReal)]
    norm_num [Real.sqrt_eq_rpow,e]
  have hs: e (fun j=>∑i∈S,f i j)=∑i∈S,e (f i):=by
    apply (WithLp.equiv (2:ℝ≥0∞) (J→ℝ)).injective
    change _=_
    ext j
    change (∑i∈S,f i j)=(PiLp.proj (𝕜:=ℝ) 2 (fun _:J=>ℝ) j) (∑i∈S,e (f i))
    rw [map_sum]
    rfl
  have h:=norm_sum_le S (fun i=>e (f i))
  rw [←hs] at h
  simp_rw [he] at h
  exact h
end
end R324
