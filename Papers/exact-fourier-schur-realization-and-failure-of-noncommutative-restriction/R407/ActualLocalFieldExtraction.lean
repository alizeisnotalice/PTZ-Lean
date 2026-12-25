import R407.ActualLocalGeneralCompression
import R407.ActualBlockCoefficient
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

def extractedLocalField (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):ℂ :=
  orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1 x

lemma extractedLocalField_measurable (T:OrbitOp (Γ:=Γ) D)(t s:Γ):
    Measurable (extractedLocalField D hD E hE hEf T t s):=orbitSlice_measurable D _ t 1

include hD in
lemma orbitSlice_ae_eq {f g:((D×Γ)×Γ)→ℂ} (hf:Measurable f)(hg:Measurable g)
    (he:f=ᵐ[orbitProductMeasure (Γ:=Γ) D] g) (t r:Γ):
    (fun x:D=>f ((x,t),r))=ᵐ[orbitDomainMeasure D] fun x=>g ((x,t),r) := by
  letI:=orbitDomain_sigmaFinite D hD
  have h: (fun p:D×Γ=>f (p,r))=ᵐ[(orbitDomainMeasure D).prod (Measure.count:Measure Γ)] fun p=>g (p,r):=
    (counted_ae_eq _ hf hg).mp he r
  exact (counted_ae_eq _ (hf.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)).mp h t

lemma extractedLocalField_restrict (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (W:Set (RealMat d))(hW:MeasurableSet W)(t s:Γ):
    extractedLocalField D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) T t s
      =ᵐ[orbitDomainMeasure D] fun x:D=>if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0 := by
  let v:=orbitLocalBasis D hD E hE hEf s
  have hc:=congrArg (fun A:OrbitOp (Γ:=Γ) D=>A v) (xProjection_commutes_VN D hD T hT W hW)
  change xProjection D W hW (T v)=T (xProjection D W hW v) at hc
  change xProjection D W hW (T v)=T (xProjection D W hW (orbitLocalBasis D hD E hE hEf s)) at hc
  rw [xProjection_localBasis D hD W E hW hE hEf s] at hc
  let f:=T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)
  have he:=xProjection_ae D W hW (T v)
  rw [hc] at he
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.1.1.val∈W then T v p else 0):=
    Measurable.ite (hW.preimage (measurable_subtype_coe.comp ((measurable_fst).comp measurable_fst)))
      (Lp.stronglyMeasurable (T v)).measurable measurable_const
  exact orbitSlice_ae_eq D hD (Lp.stronglyMeasurable f).measurable hm he t 1

lemma extractedLocalField_zero_outside (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∀ᵐ x∂orbitDomainMeasure D,x.val∉E→extractedLocalField D hD E hE hEf T t s x=0 := by
  let f:=T (orbitLocalBasis D hD E hE hEf s)
  have hp:=tensor_localBasis_support D hD T hT E hE hEf s
  have he:(fun p:((D×Γ)×Γ)=>f p)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>if p.1.1.val∈E then f p else 0:=by
    filter_upwards [hp] with p h
    by_cases hE':p.1.1.val∈E
    · simp [hE']
    · rw [if_neg hE'];exact h (Or.inl hE')
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.1.1.val∈E then f p else 0):=
    Measurable.ite (hE.preimage (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
      (Lp.stronglyMeasurable f).measurable measurable_const
  filter_upwards [orbitSlice_ae_eq D hD (Lp.stronglyMeasurable f).measurable hm he t 1] with x hx hx'
  exact hx.trans (if_neg hx')

lemma orbitLocalBasis_norm_sq (s:Γ):
    ‖orbitLocalBasis D hD E hE hEf s‖^2=(volume (D∩E)).toReal := by
  have hh:=orbitLocalBasis_pairing D hD E hE hEf s s
  rw [if_pos rfl] at hh
  have he:=congrArg Complex.re hh
  rw [show Complex.re ⟪orbitLocalBasis D hD E hE hEf s,orbitLocalBasis D hD E hE hEf s⟫_ℂ=
      ‖orbitLocalBasis D hD E hE hEf s‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,Complex.ofReal_re] at he
  exact he

/-- An actual local operator matrix entry is essentially bounded by the
true operator norm. This follows by testing every measurable finite cell,
not by postulating a decomposable operator representation. -/
theorem extractedLocalField_ae_bound (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∀ᵐ x∂orbitDomainMeasure D,‖extractedLocalField D hD E hE hEf T t s x‖≤‖T‖ := by
  letI:=orbitDomain_sigmaFinite D hD
  let a:=extractedLocalField D hD E hE hEf T t s
  have ha:=extractedLocalField_measurable D hD E hE hEf T t s
  have hh: (fun x:D=>‖a x‖ₑ^2)≤ᵐ[orbitDomainMeasure D] fun _=>ENNReal.ofReal (‖T‖^2) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ha.enorm.pow_const 2)
    intro w hw hwf
    let W: Set (RealMat d):=((↑):D→RealMat d) '' w
    have hW:MeasurableSet W:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hw
    have hpre:((↑):D→RealMat d)⁻¹' W=w:=preimage_image_eq _ Subtype.coe_injective
    have hvol:volume W=orbitDomainMeasure D w:=by
      unfold orbitDomainMeasure
      rw [(MeasurableEmbedding.subtype_coe hD).comap_apply volume w]
    let X:=E∩W
    let hX:=hE.inter hW
    let hXf:volume X<∞:=(measure_mono inter_subset_left).trans_lt hEf
    let f:=T (orbitLocalBasis D hD X hX hXf s)
    let aX:=extractedLocalField D hD X hX hXf T t s
    have he:=extractedLocalField_restrict D hD E hE hEf T hT W hW t s
    have hz:=extractedLocalField_zero_outside D hD E hE hEf T hT t s
    have hAeq:(fun x:D=>w.indicator (fun x=>‖a x‖ₑ^2) x)=ᵐ[orbitDomainMeasure D]
        fun x=>(((↑):D→RealMat d)⁻¹' X).indicator (fun x=>‖aX x‖ₑ^2) x:=by
      filter_upwards [he,hz] with x hx hz'
      change aX x=if x.val∈W then a x else 0 at hx
      change (x.val∉E→a x=0) at hz'
      have hxw:x∈w↔x.val∈W:=by rw [←hpre];rfl
      by_cases h1:x.val∈W
      · by_cases h2:x.val∈E
        · simp [X,hx,hxw,h1,h2]
        · simp [X,hx,hxw,h1,h2,hz' h2]
      · simp [X,hx,hxw,h1]
    rw [←lintegral_indicator hw,lintegral_congr_ae hAeq,
      lintegral_indicator (measurable_subtype_coe hX),lintegral_const]
    have h1:(∫⁻x:D in (((↑):D→RealMat d)⁻¹' X),‖aX x‖ₑ^2 ∂orbitDomainMeasure D)≤
        ENNReal.ofReal (‖f‖^2):=by
      rw [orbitLocal_output_energy D hD T hT X hX hXf s]
      apply lintegral_mono
      intro x
      exact ENNReal.le_tsum t
    apply h1.trans
    have hnorm:‖f‖≤‖T‖*‖orbitLocalBasis D hD X hX hXf s‖:=T.le_opNorm _
    have hsq:‖f‖^2≤‖T‖^2*(volume (D∩X)).toReal:=by
      calc
        _≤(‖T‖*‖orbitLocalBasis D hD X hX hXf s‖)^2:=by
          exact pow_le_pow_left₀ (norm_nonneg f) hnorm 2
        _=_:=by rw [mul_pow,orbitLocalBasis_norm_sq D hD X hX hXf s]
    apply (ENNReal.ofReal_le_ofReal hsq).trans
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal ((measure_mono inter_subset_right).trans_lt hXf).ne]
    rw [Measure.restrict_apply_univ,←hvol]
    exact mul_le_mul_left' (measure_mono (show D∩X⊆W from fun _ h=>h.2.2)) _
  filter_upwards [hh] with x hx
  change ‖a x‖ₑ^(2:ℕ)≤ENNReal.ofReal (‖T‖^2) at hx
  rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hx
  nlinarith [norm_nonneg (a x),norm_nonneg T]
end
end R407
