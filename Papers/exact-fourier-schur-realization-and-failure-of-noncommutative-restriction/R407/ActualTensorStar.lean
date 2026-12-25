import R407.ActualMatrixUnits
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Actual adjoints of every measurable bounded weighted matrix unit, without
the existence of any underlying free determinant-one matrix group action.
This is needed for literal matrix amplifications of a given orbit algebra. -/
lemma orbitMatrixUnit_star_weighted (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C)(hC:∀x,‖a x‖≤C) (t s:Γ) :
    star (orbitMatrixUnit D hD a ha hC0 hC t s)=
      orbitMatrixUnit D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t := by
  let U:=orbitMatrixUnit D hD a ha hC0 hC t s
  let V:=orbitMatrixUnit D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t
  change ContinuousLinearMap.adjoint U=V
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  let R:=orbitShiftMap D (s*t⁻¹)
  have hR:=orbitShiftMap_preserving D hD (s*t⁻¹)
  let Q:((D×Γ)×Γ)≃ᵐ((D×Γ)×Γ):=
    {toFun:=R,invFun:=orbitShiftMap D (s*t⁻¹)⁻¹,
     left_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     right_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     measurable_toFun:=hR.measurable,
     measurable_invFun:=(orbitShiftMap_preserving D hD (s*t⁻¹)⁻¹).measurable}
  have hEmb:MeasurableEmbedding R:=Q.measurableEmbedding
  rw [←hR.integral_comp hEmb (fun p=>⟪U f p,g p⟫_ℂ)]
  apply integral_congr_ae
  have hU:=hR.quasiMeasurePreserving.ae (orbitMatrixUnit_ae D hD a ha hC0 hC t s f)
  filter_upwards [hU,orbitMatrixUnit_ae D hD (fun x=>star (a x)) (continuous_star.measurable.comp ha) hC0
        (fun x=>by rw [norm_star];exact hC x) s t g] with p hp hq
  change ⟪U f (R p),g (R p)⟫_ℂ=⟪f p,V g p⟫_ℂ
  rw [hp,hq]
  have hts:(s*t⁻¹)⁻¹*s=t:=by group
  have hlabel:((s*t⁻¹)⁻¹*p.1.2=t)↔p.1.2=s := by
    constructor
    · intro h
      have hh:=congrArg (fun a:Γ=>(s*t⁻¹)*a) h
      simpa [mul_assoc] using hh
    · rintro rfl
      exact hts
  change ⟪(if (s*t⁻¹)⁻¹*p.1.2=t then a p.1.1*f ((p.1.1,s),p.2) else 0),
    g ((p.1.1,(s*t⁻¹)⁻¹*p.1.2),p.2)⟫_ℂ=
    ⟪f p,(if p.1.2=s then star (a p.1.1)*g ((p.1.1,t),p.2) else 0)⟫_ℂ
  rw [hlabel]
  by_cases hx:p.1.2=s
  · rw [if_pos hx,if_pos hx,hx,hts]
    have he:((p.1.1,s),p.2)=p:=Prod.ext (Prod.ext rfl hx.symm) rfl
    rw [he]
    change ⟪a p.1.1 • f p,g ((p.1.1,t),p.2)⟫_ℂ=⟪f p,star (a p.1.1) • g ((p.1.1,t),p.2)⟫_ℂ
    rw [inner_smul_left,inner_smul_right];rfl
  · simp only [if_neg hx,inner_zero_right,inner_zero_left]

theorem tensorUnitSet_star_closed (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈tensorUnitSet (Γ:=Γ) D hD) :
    star T∈tensorUnitSet (Γ:=Γ) D hD := by
  obtain ⟨a,ha,C,hC0,hC,t,s,rfl⟩:=hT
  rw [orbitMatrixUnit_star_weighted D hD a ha hC0 hC t s]
  exact ⟨fun x=>star (a x),continuous_star.measurable.comp ha,C,hC0,
    (fun x=>by rw [norm_star];exact hC x),s,t,rfl⟩

lemma star_mem_centralizer_of_star_closed {R:Type*} [Mul R] [StarMul R] (S:Set R)
    (hS:∀r∈S,star r∈S) {T:R} (hT:T∈Set.centralizer S) : star T∈Set.centralizer S := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  have h:=congrArg star (Set.mem_centralizer_iff.mp hT (star B) (hS B hB))
  simpa only [StarMul.star_mul,star_star] using h.symm

/-- The spatial double commutant is star-closed for ALL countable groups of
orbit labels, so no extra group realization is required at amplified level. -/
theorem tensorVN_star_mem_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    star T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  exact star_mem_centralizer_of_star_closed _ (fun B hB=>star_mem_centralizer_of_star_closed _
    (tensorUnitSet_star_closed D hD) hB) hT

end
end R407
