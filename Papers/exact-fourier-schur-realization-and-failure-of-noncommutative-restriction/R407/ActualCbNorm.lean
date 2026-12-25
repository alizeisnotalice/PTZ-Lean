import R407.ActualAmplifiedRestriction
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]
local instance (k:ℕ):MeasurableSpace (AmpCyclic k):=⊤
local instance (k:ℕ):MeasurableSingletonClass (AmpCyclic k):=⟨fun _=>trivial⟩
local instance (k:ℕ):TopologicalSpace (AmpCyclic k):=⊥
local instance (k:ℕ):DiscreteTopology (AmpCyclic k):=⟨rfl⟩
local instance (k:ℕ):BorelSpace (AmpCyclic k):=⟨borel_eq_top_of_discrete.symm⟩

/-- The true all finite amplified Schatten operator bound. Including
the ordinary level explicitly avoids vacuity. -/
def actualSchurCbBudget (m:Γ→ℂ)(B:ℝ):Prop:=
  0≤B ∧ finiteLabelSchurBound m p B ∧
  ∀(k:ℕ)[NeZero k],finiteLabelSchurBound (fun z:Γ×AmpCyclic k=>m z.1) p B

/-- Actual cb ambient Fourier extension budget at every finite matrix
level, on the true trace completions. The multiplier acts on each real
Haar physical matrix entry, not on a proxy. -/
def actualFourierCbBudget (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)(B:ℝ):Prop:=
  0≤B ∧
  (∃ T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p,
    IsActualFourierExtension D hD ρ hdis e he p M hM hC T ∧ ‖T‖≤B) ∧
  ∀(k:ℕ)[NeZero k],∃ T:ActualTraceLpCompletion (Γ:=Γ×AmpCyclic k) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×AmpCyclic k) D hD p,
    IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T ∧ ‖T‖≤B

include hD in
lemma positive_orbitDomain_cell (hDpos:0<volume D):
    ∃ E:Set D,MeasurableSet E ∧ orbitDomainMeasure D E≠0 ∧ orbitDomainMeasure D E≠∞:=by
  obtain ⟨E,hE,hED,hpos,hfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  refine ⟨((↑):D→RealMat d)⁻¹' E,measurable_subtype_coe hE,?_,?_⟩
  · rw [orbitDomain_preimage_measure D hD E,inter_eq_right.mpr hED]
    exact hpos.ne'
  · rw [orbitDomain_preimage_measure D hD E,inter_eq_right.mpr hED]
    exact hfin.ne

/-- True ordinary constant-label ambient operator norm equality and
its genuine common Fourier action (all sparse inputs, then closure). -/
theorem actual_constant_extension_norm (hDpos:0<volume D)(m:Γ→ℂ){C C':ℝ}
    (hm:∀g,‖m g‖≤C')(h:finiteLabelSchurBound m p C):
    IsActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p m h) ∧
    ‖actualAmbientSchur D hD p m h‖=‖completedSchur m p h‖:=by
  refine ⟨constant_actualFourierExtension D hD ρ hdis e he p m hm h,?_⟩
  obtain ⟨E,hE,hE0,hEf⟩:=positive_orbitDomain_cell D hD hDpos
  exact actualAmbientSchur_norm_eq D hD p m h E hE hE0 hEf

theorem actualSchurCbBudget_ambient (hDpos:0<volume D)(m:Γ→ℂ){C B:ℝ}
    (hm:∀g,‖m g‖≤C)(h:actualSchurCbBudget p m B):
    actualFourierCbBudget D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) B:=by
  obtain ⟨E,hE,hE0,hEf⟩:=positive_orbitDomain_cell D hD hDpos
  refine ⟨h.1,⟨actualAmbientSchur D hD p m h.2.1,constant_actualFourierExtension D hD ρ hdis e he p m hm h.2.1,?_⟩,?_⟩
  · rw [actualAmbientSchur_norm_eq D hD p m h.2.1 E hE hE0 hEf]
    exact completedSchur_norm_le m p h.1 h.2.1
  · intro k hK
    letI:=hK
    let mK:Γ×AmpCyclic k→ℂ:=fun z=>m z.1
    have hb:=h.2.2 k
    refine ⟨actualAmbientSchur D hD p mK hb,amp_constant_actualFourierExtension D hD ρ hdis e he p m hm hb,?_⟩
    rw [actualAmbientSchur_norm_eq D hD p mK hb E hE hE0 hEf]
    exact completedSchur_norm_le mK p h.1 hb

include hDX hU in
theorem actualFourierCbBudget_restrict (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g)){C B:ℝ}
    (hC0:0≤C)(hC:∀z,‖M z‖≤C)(h:actualFourierCbBudget D hD ρ hdis e he p M hM hC B):
    actualSchurCbBudget p (fun g=>M (0,g)) B:=by
  refine ⟨h.1,?_,?_⟩
  · obtain ⟨T,hT,hB⟩:=h.2.1
    have hSchur:=actual_restriction_finiteLabelSchurBound D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC T hT
    intro F A
    exact (hSchur F A).trans (mul_le_mul_of_nonneg_right hB (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))
  · intro k hK
    letI:=hK
    obtain ⟨T,hT,hB⟩:=h.2.2 k
    have hSchur:=amp_actual_restriction_finiteLabelSchurBound D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC0 hC T hT
    intro F A
    exact (hSchur F A).trans (mul_le_mul_of_nonneg_right hB (@finiteSchatten_nonneg F _ (schurLabelsDecEq F) p A))

/-- Actual completely bounded quotient norm expressed as the infimum of
the exact uniform operator budget sets; their equality is proved below. -/
def actualSchurCbNorm (m:Γ→ℂ):ℝ:=sInf {B|actualSchurCbBudget p m B}
def actualQuotientBudgets (m:Γ→ℂ):Set ℝ:=
  {B|∃ (M:RealMat d×Γ→ℂ)(hM:Measurable M), (∀g,Continuous fun x=>M (x,g)) ∧
    (∀g,M (0,g)=m g) ∧ ∃(C:ℝ)(hC0:0≤C)(hC:∀z,‖M z‖≤C),
      actualFourierCbBudget D hD ρ hdis e he p M hM hC B}

include hDX hU in
/-- Literal exact completely bounded restriction image at every finite
operator budget, and the infimum of extension norms is attained by the
constant extension. This is stronger than just an equality of infima. -/
theorem actual_quotient_budget_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C):
    actualQuotientBudgets D hD ρ hdis e he p m={B|actualSchurCbBudget p m B}:=by
  ext B
  constructor
  · rintro ⟨M,hM,hMc,hMm,C',hC'0,hC',h⟩
    have hh:=actualFourierCbBudget_restrict D hD ρ hDX hU hdis e he p hDpos hHom M hM hMc hC'0 hC' h
    have heq:(fun g=>M (0,g))=m:=funext hMm
    rwa [heq] at hh
  · intro h
    refine ⟨fun z=>m z.2,(measurable_of_countable m).comp measurable_snd,fun g=>by change Continuous (fun _:RealMat d=>m g);exact continuous_const,fun g=>rfl,C,hC0,fun z=>hm z.2,?_⟩
    exact actualSchurCbBudget_ambient D hD ρ hdis e he p hDpos m hm h

include hDX hU in
theorem actual_quotient_norm_eq (hDpos:0<volume D)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (m:Γ→ℂ){C:ℝ}(hC0:0≤C)(hm:∀g,‖m g‖≤C):
    sInf (actualQuotientBudgets D hD ρ hdis e he p m)=actualSchurCbNorm p m:=by
  rw [actual_quotient_budget_eq D hD ρ hDX hU hdis e he p hDpos hHom m hC0 hm]
  rfl

end
end R407
