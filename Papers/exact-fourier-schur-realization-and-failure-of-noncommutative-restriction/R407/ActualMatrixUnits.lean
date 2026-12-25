import R407.ActualOrbitDiagonals
namespace R407
open MeasureTheory Filter Set Function Matrix
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1200000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)

def weightedCorner (a:D→ℂ) (t:Γ) (p:D×Γ) : ℂ := if p.2=t then a p.1 else 0
lemma weightedCorner_measurable (a:D→ℂ) (ha:Measurable a) (t:Γ) : Measurable (weightedCorner D a t) := by
  apply measurable_from_prod_countable
  intro s
  change Measurable (fun x:D=>if s=t then a x else 0)
  by_cases hs:s=t
  · simpa [hs] using ha
  · simp [hs,measurable_const]
lemma weightedCorner_bound (a:D→ℂ) {C:ℝ} (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t:Γ) :
    ∀p,‖weightedCorner D a t p‖≤C := by
  intro p
  by_cases hp:p.2=t <;> simp [weightedCorner,hp,hC,hC0]

/-- Genuine weighted matrix unit, acting only in the t,s coordinate and
leaving x and the independent representation multiplicity r invariant. -/
def orbitMatrixUnit (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t s:Γ) :
    orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  (orbitDiagonal D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t)).comp (orbitShiftOp D hD (t*s⁻¹))

lemma orbitMatrixUnit_ae (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t s:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitMatrixUnit D hD a ha hC0 hC t s f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t then a p.1.1*f ((p.1.1,s),p.2) else 0 := by
  have h1:=orbitDiagonal_ae D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t) (orbitShiftOp D hD (t*s⁻¹) f)
  have h2:=orbitShiftOp_ae D hD (t*s⁻¹) f
  filter_upwards [h1,h2] with p hp1 hp2
  change orbitDiagonal D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t) (orbitShiftOp D hD (t*s⁻¹) f) p=_
  rw [hp1,hp2]
  by_cases hp:p.1.2=t
  · simp only [weightedCorner,hp,if_pos,orbitShiftMap]
    have he:(t*s⁻¹)⁻¹*t=s:=by group
    rw [he]
  · simp [weightedCorner,hp]

def orbitQ (t:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t t

lemma orbitQ_ae (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitQ D hD t f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t then f p else 0 := by
  have h:=orbitMatrixUnit_ae D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t t f
  filter_upwards [h] with p hp
  change orbitMatrixUnit D hD _ _ _ _ t t f p=_
  rw [hp]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos,one_mul]
    congr 1
    exact Prod.ext (Prod.ext rfl ht.symm) rfl
  · simp [ht]

/-- The genuine countable coordinate projections jointly separate every
operator. This supplies the exact infinite-corner argument without assuming
a finite approximation or operator-algebra closure statement. -/
lemma orbitQ_jointly_separate (A B:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (h:∀t:Γ,(orbitQ D hD t).comp A=(orbitQ D hD t).comp B) : A=B := by
  ext f
  have he (t:Γ) : ∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D,
      (if p.1.2=t then A f p else 0)=(if p.1.2=t then B f p else 0) := by
    have h1:=orbitQ_ae D hD t (A f)
    have h2:=orbitQ_ae D hD t (B f)
    have h3:=congrArg (fun X:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>X f) (h t)
    change orbitQ D hD t (A f)=orbitQ D hD t (B f) at h3
    rw [h3] at h1
    exact h1.symm.trans h2
  filter_upwards [(ae_all_iff.mpr he)] with p hp
  exact by simpa only [if_pos rfl] using hp p.1.2

lemma orbitQ_diagonal (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C)
    (hC:∀p,‖b p‖≤C) (t:Γ) :
    (orbitQ D hD t).comp (orbitDiagonal D b hb hC)=
      orbitMatrixUnit D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t := by
  ext f
  have h1:=orbitQ_ae D hD t (orbitDiagonal D b hb hC f)
  have h2:=orbitDiagonal_ae D b hb hC f
  have h3:=orbitMatrixUnit_ae D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t f
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  change orbitQ D hD t (orbitDiagonal D b hb hC f) p=_
  rw [hp1,hp2,hp3]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos]
    have he:((p.1.1,t),p.2)=p:=Prod.ext (Prod.ext rfl ht.symm) rfl
    rw [he]
    exact congrArg (fun q=>b q * f p) (Prod.ext rfl ht)
  · simp [ht]

lemma orbitQ_shift (t g:Γ) :
    (orbitQ D hD t).comp (orbitShiftOp D hD g)=
      orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t) := by
  ext f
  have h1:=orbitQ_ae D hD t (orbitShiftOp D hD g f)
  have h2:=orbitShiftOp_ae D hD g f
  have h3:=orbitMatrixUnit_ae D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t) f
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  change orbitQ D hD t (orbitShiftOp D hD g f) p=_
  rw [hp1,hp2,hp3]
  by_cases ht:p.1.2=t <;> simp [ht,orbitShiftMap]

def tensorUnitSet : Set (orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) :=
  {A|∃(a:D→ℂ)(ha:Measurable a)(C:ℝ)(hC0:0≤C)(hC:∀x,‖a x‖≤C)(t s:Γ),
       A=orbitMatrixUnit D hD a ha hC0 hC t s}

/-- Any operator commuting with all genuine scalar matrix corners commutes
with all measurable bounded orbit diagonal fields and all countable shifts. -/
lemma tensor_commutes_diagonal (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))
    (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C) (hC:∀p,‖b p‖≤C) :
    T.comp (orbitDiagonal D b hb hC)=(orbitDiagonal D b hb hC).comp T := by
  apply orbitQ_jointly_separate D hD
  intro t
  have ht : orbitQ D hD t∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,t,rfl⟩
  have hQ := (Set.mem_centralizer_iff.mp hT) _ ht
  have hcorner : orbitMatrixUnit D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t
      ∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun x=>b (x,t),hb.comp measurable_prodMk_right,C,hC0,fun x=>hC (x,t),t,t,rfl⟩
  have hB := (Set.mem_centralizer_iff.mp hT) _ hcorner
  change (orbitQ D hD t).comp T=T.comp (orbitQ D hD t) at hQ
  change (orbitMatrixUnit D hD _ _ _ _ t t).comp T=T.comp (orbitMatrixUnit D hD _ _ _ _ t t) at hB
  rw [←ContinuousLinearMap.comp_assoc,hQ,ContinuousLinearMap.comp_assoc,orbitQ_diagonal D hD b hb hC0 hC,
    ←hB,←orbitQ_diagonal D hD b hb hC0 hC,ContinuousLinearMap.comp_assoc]

lemma tensor_commutes_shift (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) (g:Γ) :
    T.comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp T := by
  apply orbitQ_jointly_separate D hD
  intro t
  have ht : orbitQ D hD t∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,t,rfl⟩
  have hQ := (Set.mem_centralizer_iff.mp hT) _ ht
  have hcorner : orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t)
      ∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,g⁻¹*t,rfl⟩
  have hB := (Set.mem_centralizer_iff.mp hT) _ hcorner
  change (orbitQ D hD t).comp T=T.comp (orbitQ D hD t) at hQ
  change (orbitMatrixUnit D hD _ _ _ _ t (g⁻¹*t)).comp T=T.comp (orbitMatrixUnit D hD _ _ _ _ t (g⁻¹*t)) at hB
  rw [←ContinuousLinearMap.comp_assoc,hQ,ContinuousLinearMap.comp_assoc,orbitQ_shift D hD t g,
    ←hB,←orbitQ_shift D hD t g,ContinuousLinearMap.comp_assoc]

end
end R407
