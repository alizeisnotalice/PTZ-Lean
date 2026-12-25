import R407.ActualBicommutant
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def cornerField (E:Set (RealMat d)) (t₀:Γ) (x:RealMat d) (t s:Γ) : ℂ :=
  if t=t₀ ∧ s=t₀ then E.indicator (fun _=>1) x else 0

lemma cornerField_measurable (E:Set (RealMat d)) (hE:MeasurableSet E) (t₀ t s:Γ) :
    Measurable (fun x=>cornerField E t₀ x t s) := by
  by_cases h:t=t₀∧s=t₀
  · simpa [cornerField,h] using (measurable_const.indicator hE : Measurable (E.indicator (fun _=>(1:ℂ))))
  · simp [cornerField,h,measurable_const]

lemma cornerField_countable_energy (E:Set (RealMat d)) (t₀:Γ) (x:RealMat d) :
    ∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 =
      E.indicator (fun _=>(1:ℝ≥0∞)) x := by
  have hrow (t:Γ) (ht:t≠t₀) : (∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2)=0 := by
    simp [cornerField,ht]
  rw [tsum_eq_single t₀ hrow]
  rw [tsum_eq_single t₀]
  · by_cases hx:x∈E <;> simp [cornerField,hx]
  · intro s hs
    simp [cornerField,hs]

lemma cornerField_integrated_energy (D E:Set (RealMat d)) (hE:MeasurableSet E) (hED:E⊆D) (t₀:Γ) :
    ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 ∂volume=volume E := by
  simp_rw [cornerField_countable_energy]
  rw [lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [Measure.restrict_apply hE,inter_eq_left.mpr hED]

/-- Exact Haar L² witness for every diagonal corner in the genuine Borel
transversal. This proves the square-energy computation underlying the
paper's trace argument, independently of an assumed Plancherel trace. -/
theorem actual_corner_L2_witnesses (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧
      0<(volume:Measure (RealMat d)) D ∧
      ∀E:Set (RealMat d),MeasurableSet E→E⊆D→volume E<∞→∀t₀:Γ,
      ∃f:HaarHilbert (actualHaar ρ),ENNReal.ofReal (‖f‖^2)=volume E ∧
        ∀t s:Γ,(fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
          =ᵐ[volume.restrict D] (fun x=>cornerField E t₀ x t s) := by
  obtain ⟨D,hD,hDX,hpos,henergy,hrec⟩:=actual_all_field_recovery ρ hρ
  refine ⟨D,hD,hDX,hpos,fun E hE hED hEfin t₀=>?_⟩
  have hE' := cornerField_integrated_energy D E hE hED t₀
  obtain ⟨f,hfield⟩:=hrec (cornerField E t₀) (cornerField_measurable E hE t₀) (by rwa [hE'])
  have hb : ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
      (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
      ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 ∂volume := by
    apply lintegral_congr_ae
    have h : ∀ᵐ x ∂(volume:Measure (RealMat d)).restrict D,∀t s:Γ,
      actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s=cornerField E t₀ x t s :=
        ae_all_iff.mpr (fun t=>ae_all_iff.mpr (hfield t))
    filter_upwards [h] with x hx
    simp_rw [hx]
  exact ⟨f,(henergy f).symm.trans (hb.trans hE'),hfield⟩

def orbitCornerProj (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t t

lemma orbitCornerProj_ae (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitCornerProj D hD E hE t f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t ∧ p.1.1.val∈E then f p else 0 := by
  have h:=orbitMatrixUnit_ae D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t t f
  filter_upwards [h] with p hp
  change orbitMatrixUnit D hD _ _ _ _ t t f p=_
  rw [hp]
  by_cases hp1:p.1.2=t <;> by_cases hp2:p.1.1.val∈E <;> simp [hp1,hp2]
  exact congrArg (fun q=>f q) (Prod.ext (Prod.ext rfl hp1.symm) rfl)

theorem orbitCornerProj_projection (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) :
    (orbitCornerProj D hD E hE t).comp (orbitCornerProj D hD E hE t)=orbitCornerProj D hD E hE t ∧
    IsSelfAdjoint (orbitCornerProj D hD E hE t) := by
  let Q:=orbitCornerProj D hD E hE t
  constructor
  · ext f
    have h1:=orbitCornerProj_ae D hD E hE t (Q f)
    have h2:=orbitCornerProj_ae D hD E hE t f
    filter_upwards [h1,h2] with p hp1 hp2
    change Q (Q f) p=Q f p
    rw [hp1,hp2]
    by_cases h:p.1.2=t∧p.1.1.val∈E <;> simp [h]
  · change ContinuousLinearMap.adjoint Q=Q
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [orbitCornerProj_ae D hD E hE t g,orbitCornerProj_ae D hD E hE t f] with p hg hf
    change ⟪Q g p,f p⟫_ℂ=⟪g p,Q f p⟫_ℂ
    rw [show Q g p=if p.1.2=t∧p.1.1.val∈E then g p else 0 from hg,
      show Q f p=if p.1.2=t∧p.1.1.val∈E then f p else 0 from hf]
    by_cases h:p.1.2=t∧p.1.1.val∈E <;> simp [h]

end
end R407
