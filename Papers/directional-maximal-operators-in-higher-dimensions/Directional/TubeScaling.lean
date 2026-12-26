import Directional.TransportThickening
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def axialForm (v:V):Form V where
  toFun:=axialParam v
  map_add' a b:=by unfold axialParam;rw [inner_add_right,add_div]
  map_smul' c a:=by unfold axialParam;rw [real_inner_smul_right,smul_eq_mul,mul_div_assoc];rfl

lemma axialForm_self {v:V} (hv:v≠0):axialForm v v=1:=by
  change axialParam v v=1
  simpa using axialParam_smul_self hv 1

lemma axialParam_add_smul {v:V} (hv:v≠0) (x:V) (t:ℝ):
    axialParam v (x+t•v)=axialParam v x+t:=by
  change axialForm v (x+t•v)=axialForm v x+t
  rw [map_add,map_smul,axialForm_self hv,smul_eq_mul,mul_one]

lemma transversePart_add_smul {v:V} (hv:v≠0) (x:V) (t:ℝ):
    transversePart v (x+t•v)=transversePart v x:=by
  unfold transversePart
  rw [axialParam_add_smul hv,add_smul]
  abel

lemma tubeSplit_image {v:V} (hv:v≠0) (r A:ℝ):
    chartSplit (axialForm v) v (axialForm_self hv) '' circularTube 0 v r A =
      Icc (-A/2) (A/2) ×ˢ {x:LinearMap.ker (axialForm v) | ‖x‖≤r}:=by
  let L:=chartSplit (axialForm v) v (axialForm_self hv)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h:(|axialParam v x|≤A/2 ∧ ‖transversePart v x‖≤r):=by simpa [circularTube] using hx
    exact ⟨by change -A/2≤axialParam v x ∧ axialParam v x≤A/2
              simpa [neg_div] using abs_le.mp h.1,h.2⟩
  · intro hz
    refine ⟨L.symm z,?_,L.apply_symm_apply z⟩
    have hr:=L.apply_symm_apply z
    have h1:axialParam v (L.symm z)=z.1:=congrArg Prod.fst hr
    have h2:transversePart v (L.symm z)=z.2.val:=congrArg (fun w=>w.2.val) hr
    change |axialParam v (L.symm z-0)|≤A/2 ∧ ‖transversePart v (L.symm z-0)‖≤r
    rw [sub_zero,h1,h2]
    exact ⟨abs_le.mpr (by simpa [neg_div] using hz.1),hz.2⟩

lemma tube_center_measure (μ:Measure V) [μ.IsAddHaarMeasure] (c v:V) (r A:ℝ):
    μ (circularTube c v r A)=μ (circularTube 0 v r A):=by
  rw [←measure_preimage_add_right μ (-c) (circularTube 0 v r A)]
  congr 1
  ext x
  simp [circularTube,sub_eq_add_neg]

/-- The volume of the actual circular tube changes by exactly A under
length-only dilation, even after arbitrary choice of midpoint. -/
theorem actual_tube_volume_scaling_real (μ:Measure V) [μ.IsAddHaarMeasure]
    {c v:V} (hv:v≠0) (r:ℝ) {A:ℝ} (hA:0≤A):
    μ.real (circularTube c v r A)=A*μ.real (circularTube c v r 1):=by
  let H:=LinearMap.ker (axialForm v)
  let ν:Measure H:=Measure.addHaar
  let ρ:Measure (ℝ×H):=volume.prod ν
  letI : ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI : ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let L:=chartSplit (axialForm v) v (axialForm_self hv)
  let K:Set H:={x|‖x‖≤r}
  obtain ⟨k,hk,hscale⟩:=actual_haar_image_scaling L μ ρ
  have hformula (B:ℝ) (hB:0≤B):k*μ.real (circularTube 0 v r B)=B*ν.real K:=by
    rw [←hscale _ (circularTube_closed _ _ _ _).measurableSet]
    change ρ.real (L '' circularTube 0 v r B)=_
    rw [tubeSplit_image hv]
    change (ρ (Icc (-B/2) (B/2) ×ˢ K)).toReal=_
    rw [show ρ=volume.prod ν from rfl,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith:0≤B/2-(-B/2))]
    ring_nf
    rfl
  have h:=hformula A hA
  have h1:=hformula 1 zero_le_one
  simp only [one_mul] at h1
  have he:k*μ.real (circularTube 0 v r A)=k*(A*μ.real (circularTube 0 v r 1)):=by
    rw [h,h1.symm];ring
  have ht:=mul_left_cancel₀ hk.ne' he
  simpa only [measureReal_def,tube_center_measure μ c v] using ht

theorem actual_tube_volume_scaling (μ:Measure V) [μ.IsAddHaarMeasure]
    {c v:V} (hv:v≠0) (r:ℝ) {A:ℝ} (hA:0≤A):
    μ (circularTube c v r A)=ENNReal.ofReal A*μ (circularTube c v r 1):=by
  have h:=actual_tube_volume_scaling_real μ hv r hA (c:=c)
  have h1:μ (circularTube c v r 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have h2:μ (circularTube c v r A)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  apply congrArg ENNReal.ofReal at h
  rwa [measureReal_def,measureReal_def,ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal h1,ENNReal.ofReal_toReal h2] at h
end
end Directional
