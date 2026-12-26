import Directional.ActualTubeMeasurable
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def tubeSliceCenter (P:ActualTube V) (x y:V) (b:ℝ):ℝ:=
  b*(axialParam P.displacement (y-P.center)-axialParam P.displacement (x-P.center))
def tubeSliceRadius (P:ActualTube V) (b:ℝ):ℝ:=|b| * P.radius/‖P.displacement‖
def tubeSlice (P:ActualTube V) (x y:V) (b:ℝ):Set ℝ:=
  Icc (tubeSliceCenter P x y b-tubeSliceRadius P b) (tubeSliceCenter P x y b+tubeSliceRadius P b)

lemma tubeSliceRadius_pos {P:ActualTube V}(hP:tubeProper P){b:ℝ}(hb:b≠0):0<tubeSliceRadius P b:=
  div_pos (mul_pos (abs_pos.mpr hb) hP.2.1) hP.1

lemma tubeSliceRadius_le {P:ActualTube V}(hP:tubeProper P)(b:ℝ):
    tubeSliceRadius P b≤|b|:=by
  unfold tubeSliceRadius
  exact (div_le_iff₀ hP.1).mpr (mul_le_mul_of_nonneg_left hP.2.2 (abs_nonneg b))

lemma tubeSliceCenter_le {P:ActualTube V}{x y:V}(hx:x∈P.set 1)(hy:y∈P.set 1)(b:ℝ):
    |tubeSliceCenter P x y b|≤|b|:=by
  unfold tubeSliceCenter
  rw [abs_mul]
  have h1:=abs_sub (axialParam P.displacement (y-P.center)) (axialParam P.displacement (x-P.center))
  have h2:|axialParam P.displacement (y-P.center)|+|axialParam P.displacement (x-P.center)|≤1:=by
    linarith [hx.1,hy.1]
  calc
    _≤|b| * 1:=mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg b)
    _=_:=mul_one _

lemma tubeSlice_subset_time {P:ActualTube V}(hP:tubeProper P){x y:V}(hx:x∈P.set 1)(hy:y∈P.set 1)(b:ℝ):
    tubeSlice P x y b⊆Icc (-(2*|b|)) (2*|b|):=by
  intro s hs
  have hc:=abs_le.mp (tubeSliceCenter_le hx hy b)
  have hr:=tubeSliceRadius_le hP b
  change tubeSliceCenter P x y b-tubeSliceRadius P b≤s∧s≤tubeSliceCenter P x y b+tubeSliceRadius P b at hs
  exact ⟨by linarith [hc.1,hr,hs.1],by linarith [hc.2,hr,hs.2]⟩

lemma tubeSlice_volume {P:ActualTube V}(hP:tubeProper P){b:ℝ}(hb:b≠0)(x y:V):
    (volume:Measure ℝ) (tubeSlice P x y b)=ENNReal.ofReal (2*tubeSliceRadius P b):=by
  unfold tubeSlice
  rw [Real.volume_Icc]
  congr 1
  ring

/-- The actual balls covering a given point of a circular tube include
all times in the true interval of length 2b*r/L. -/
lemma tubeSlice_ball {P:ActualTube V}(hP:tubeProper P){x y u:V}(hx:x∈P.set 1)(hy:y∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u){s:ℝ}(hs:s∈tubeSlice P x y b):
    y∈ball (x+s•u) (4*P.radius):=by
  let v:=P.displacement
  let a:=axialParam v (y-P.center)-axialParam v (x-P.center)
  have hA:|s-b*a|≤tubeSliceRadius P b:=by
    change b*a-tubeSliceRadius P b≤s∧s≤b*a+tubeSliceRadius P b at hs
    exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hB:|a-s/b| *‖v‖≤P.radius:=by
    have hL:0<‖v‖:=hP.1
    have hbA:0 < |b| :=abs_pos.mpr hb
    have he:a-s/b=-(s-b*a)/b:=by field_simp <;> ring
    rw [he,abs_div,abs_neg]
    calc
      _≤(tubeSliceRadius P b/|b|)*‖v‖:=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hbA.le) hL.le
      _=P.radius:=by unfold tubeSliceRadius v;field_simp [hL.ne',hbA.ne'] <;> ring
  have hsV:s•u=(s/b)•v:=by
    change s•u=(s/b)•P.displacement
    rw [hbv,smul_smul,div_mul_cancel₀ _ hb]
  have hdiff:y-(x+s•u)=(a-s/b)•v+(transversePart v (y-P.center)-transversePart v (x-P.center)):=by
    rw [hsV]
    unfold transversePart a
    rw [sub_smul,sub_smul]
    abel
  rw [mem_ball,dist_eq_norm,hdiff]
  have htrans:‖transversePart v (y-P.center)-transversePart v (x-P.center)‖≤2*P.radius:=
    (norm_sub_le _ _).trans (by linarith [hx.2,hy.2])
  have hnorm:=norm_add_le ((a-s/b)•v) (transversePart v (y-P.center)-transversePart v (x-P.center))
  rw [norm_smul,Real.norm_eq_abs] at hnorm
  exact hnorm.trans_lt (by linarith [hB,htrans,hP.2.1])

lemma tube_volume_bound {d:ℕ}(P:ActualTube (EVec d))(hP:tubeProper P):
    ENNReal.ofReal (P.radius/‖P.displacement‖)*volume (P.set 1)≥volume (ball P.center (P.radius/2)):=by
  have hsub:=ball_subset_axial_tube (c:=P.center) (norm_ne_zero_iff.mp hP.1.ne') hP.2.1
  have h:=measure_mono (μ:=volume) hsub
  rwa [actual_tube_volume_scaling volume (norm_ne_zero_iff.mp hP.1.ne') P.radius
      (div_nonneg hP.2.1.le hP.1.le)] at h
end
end Directional
