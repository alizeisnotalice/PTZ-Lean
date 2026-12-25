import R407.ActualSimpleCornerApprox
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
variable (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)
variable (hWE:W⊆E)(hWD:W⊆D)

include hD hWD in
lemma orbitDomain_cell_measure:
    orbitDomainMeasure D (((↑):D→RealMat d)⁻¹' W)=volume W := by
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact hy
  · intro hx;exact ⟨⟨x,hWD hx⟩,hx,rfl⟩

include hD hWD in
lemma normalizedLocalEntry_integral (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hW0:volume W≠0)(t s:Γ):
    ⟪normalizedOrbitLocalBasis D hD W hW hWf t,T (normalizedOrbitLocalBasis D hD W hW hWf s)⟫_ℂ=
      ((volume W).toReal:ℂ)⁻¹ * ∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D := by
  let a:=Real.sqrt (volume W).toReal
  have ha:0<a:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hW0 hWf.ne)
  have ha2:a^2=(volume W).toReal:=Real.sq_sqrt ENNReal.toReal_nonneg
  have hDW:D∩W=W:=inter_eq_right.mpr hWD
  unfold normalizedOrbitLocalBasis
  rw [hDW,map_smul,inner_smul_left,inner_smul_right,orbitLocalBasis_inner D hD W hW hWf t]
  change ((star ((a:ℂ)⁻¹))*((a:ℂ)⁻¹*∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D))=_
  rw [show star ((a:ℂ)⁻¹)=(a:ℂ)⁻¹ by simp [Complex.star_def]]
  have he:(a:ℂ)⁻¹*(a:ℂ)⁻¹=((volume W).toReal:ℂ)⁻¹:=by
    rw [←ha2,Complex.ofReal_pow,pow_two,_root_.mul_inv_rev]
  rw [←mul_assoc,he]

include hWE in
lemma extractedLocalField_on_subcell (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    ∫x in (((↑):D→RealMat d)⁻¹' W),extractedLocalField D hD W hW hWf T t s x ∂orbitDomainMeasure D=
      ∫x in (((↑):D→RealMat d)⁻¹' W),boundedLocalEntry D hD E hE hEf T t s x ∂orbitDomainMeasure D := by
  have hI:E∩W=W:=inter_eq_right.mpr hWE
  have he:=extractedLocalField_restrict D hD E hE hEf T hT W hW t s
  have hChange (X Y:Set (RealMat d))(hXY:X=Y)(hX:MeasurableSet X)(hY:MeasurableSet Y)
      (hXf:volume X<∞)(hYf:volume Y<∞):
      extractedLocalField D hD X hX hXf T t s=extractedLocalField D hD Y hY hYf T t s:=by
    subst Y;rfl
  rw [hChange _ _ hI (hE.inter hW) hW ((measure_mono inter_subset_left).trans_lt hEf) hWf] at he
  change ∀ᵐ x∂orbitDomainMeasure D,extractedLocalField D hD W hW hWf T t s x=(if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0) at he
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (boundedLocalEntry_ae D hD E hE hEf T hT t s),
    ae_restrict_mem (measurable_subtype_coe hW)] with x h1 h2 hx
  change x.val∈W at hx
  rw [h1,if_pos hx,h2]

include hWE hWD in
/-- Exact average entry and uniform comparison to any constant c on
the actual cell, for finite matrix compressions extracted from true VN
operators. The complex average is the normalized Hilbert pairing. -/
theorem actual_averageEntry_close (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hW0:volume W≠0)(t s:Γ)(c:ℂ){δ:ℝ}(hδ:0≤δ)
    (hc:∀x:D,x.val∈W→‖boundedLocalEntry D hD E hE hEf T t s x-c‖≤δ):
    ‖⟪normalizedOrbitLocalBasis D hD W hW hWf t,T (normalizedOrbitLocalBasis D hD W hW hWf s)⟫_ℂ-c‖≤δ := by
  let r:ℝ:=(volume W).toReal
  let w:Set D:=((↑):D→RealMat d)⁻¹' W
  let μ:=orbitDomainMeasure D
  let a:=boundedLocalEntry D hD E hE hEf T t s
  have hμ:μ w=volume W:=orbitDomain_cell_measure D hD W hWD
  have hr:0<r:=ENNReal.toReal_pos hW0 hWf.ne
  have hwf:μ w<∞:=by rwa [hμ]
  have hi:IntegrableOn a w μ:=Measure.integrableOn_of_bounded hwf.ne
    (boundedLocalEntry_measurable D hD E hE hEf T t s).aestronglyMeasurable
    (Eventually.of_forall (boundedLocalEntry_bound D hD E hE hEf T t s))
  have hci:IntegrableOn (fun _:D=>c) w μ:=integrableOn_const hwf.ne
  rw [normalizedLocalEntry_integral D hD W hW hWf hWD T hT hW0 t s,
    extractedLocalField_on_subcell D hD E hE hEf W hW hWf hWE T hT t s]
  change ‖(r:ℂ)⁻¹*(∫x in w,a x ∂μ)-c‖≤δ
  have he:(∫x in w,(a x-c) ∂μ)=(∫x in w,a x ∂μ)-(r:ℂ)*c := by
    rw [integral_sub hi hci,integral_const,Measure.real,Measure.restrict_apply_univ,hμ]
    rfl
  have hc' : ‖∫x in w,(a x-c) ∂μ‖≤δ*r:=by
    have hh:=norm_setIntegral_le_of_norm_le_const_ae' hwf (Eventually.of_forall hc)
    simpa only [Measure.real,hμ] using hh
  have hrC:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  have eqn:(r:ℂ)⁻¹*(∫x in w,a x ∂μ)-c=(r:ℂ)⁻¹*∫x in w,(a x-c) ∂μ:=by rw [he];field_simp
  rw [eqn,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hr.le)).trans
  field_simp
end
end R407
