import R407.ActualWeakConvolution
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Every bounded measurable multiplier on x and the independent r
multiplicity lies in the commutant of the spatial tensor generators. -/
def orbitFixedMultiplier (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (fun p:(D×Γ)×Γ=>b (p.1.1,p.2))
    (hb.comp (measurable_fst.fst.prodMk measurable_snd)) (fun p=>hC _)

lemma orbitFixedMultiplier_ae (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (f:orbitHilbert (Γ:=Γ) D) :
    (orbitFixedMultiplier D b hb hC f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>b (p.1.1,p.2)*f p := boundedMulOp_ae _ _ _ f

lemma orbitFixedMultiplier_commutes_diag (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (a:D×Γ→ℂ) (ha:Measurable a) {A:ℝ} (hA:∀p,‖a p‖≤A) :
    (orbitFixedMultiplier D b hb hC).comp (orbitDiagonal D a ha hA)=
      (orbitDiagonal D a ha hA).comp (orbitFixedMultiplier D b hb hC) := by
  ext f
  filter_upwards [orbitFixedMultiplier_ae D b hb hC (orbitDiagonal D a ha hA f),
    orbitDiagonal_ae D a ha hA f,
    orbitDiagonal_ae D a ha hA (orbitFixedMultiplier D b hb hC f),orbitFixedMultiplier_ae D b hb hC f] with p h1 h2 h3 h4
  change orbitFixedMultiplier D b hb hC (orbitDiagonal D a ha hA f) p =
    orbitDiagonal D a ha hA (orbitFixedMultiplier D b hb hC f) p
  rw [h1,h2,h3,h4]
  ring

lemma orbitFixedMultiplier_commutes_shift (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (g:Γ) :
    (orbitFixedMultiplier D b hb hC).comp (orbitShiftOp D hD g)=
      (orbitShiftOp D hD g).comp (orbitFixedMultiplier D b hb hC) := by
  ext f
  have h4:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitFixedMultiplier_ae D b hb hC f)
  filter_upwards [orbitFixedMultiplier_ae D b hb hC (orbitShiftOp D hD g f),
    orbitShiftOp_ae D hD g f,orbitShiftOp_ae D hD g (orbitFixedMultiplier D b hb hC f),h4] with p h1 h2 h3 h4
  change orbitFixedMultiplier D b hb hC (orbitShiftOp D hD g f) p =
    orbitShiftOp D hD g (orbitFixedMultiplier D b hb hC f) p
  rw [h1,h2,h3,h4]
  rfl

theorem orbitFixedMultiplier_mem_centralizer (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitFixedMultiplier D b hb hC∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  apply Set.mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,C',hC0,hCa,t,s,rfl⟩
  change (orbitMatrixUnit D hD a ha hC0 hCa t s).comp (orbitFixedMultiplier D b hb hC) =
    (orbitFixedMultiplier D b hb hC).comp (orbitMatrixUnit D hD a ha hC0 hCa t s)
  unfold orbitMatrixUnit
  rw [ContinuousLinearMap.comp_assoc,←orbitFixedMultiplier_commutes_shift D hD b hb hC,
    ←ContinuousLinearMap.comp_assoc,←orbitFixedMultiplier_commutes_diag D b hb hC,
    ContinuousLinearMap.comp_assoc]

def xProjection (S:Set (RealMat d)) (hS:MeasurableSet S) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitFixedMultiplier D (C:=1) (fun p:D×Γ=>S.indicator (fun _=>(1:ℂ)) p.1.val)
    ((measurable_const.indicator hS).comp (measurable_subtype_coe.comp measurable_fst))
    (fun p=>by by_cases hp:p.1.val∈S <;> simp [hp])

def rProjection (r:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitFixedMultiplier D (C:=1) (fun p:D×Γ=>({r}:Set Γ).indicator (fun _=>(1:ℂ)) p.2)
    ((measurable_const.indicator (measurableSet_singleton r)).comp measurable_snd)
    (fun p=>by by_cases hp:p.2=r <;> simp [hp])

lemma xProjection_ae (S:Set (RealMat d)) (hS:MeasurableSet S) (f:orbitHilbert (Γ:=Γ) D) :
    (xProjection (Γ:=Γ) D S hS f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈S then f p else 0 := by
  have h:=orbitFixedMultiplier_ae D (C:=1) (fun p:D×Γ=>S.indicator (fun _=>(1:ℂ)) p.1.val)
    ((measurable_const.indicator hS).comp (measurable_subtype_coe.comp measurable_fst))
    (fun p=>by by_cases hp:p.1.val∈S <;> simp [hp]) f
  filter_upwards [h] with p hp
  change xProjection D S hS f p=S.indicator (fun _=>1) p.1.1.val*f p at hp
  rw [hp]
  by_cases hx:p.1.1.val∈S <;> simp [hx]

lemma rProjection_ae (r:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (rProjection D r f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.2=r then f p else 0 := by
  have h:=orbitFixedMultiplier_ae D (C:=1) (fun p:D×Γ=>({r}:Set Γ).indicator (fun _=>(1:ℂ)) p.2)
    ((measurable_const.indicator (measurableSet_singleton r)).comp measurable_snd)
    (fun p=>by by_cases hp:p.2=r <;> simp [hp]) f
  filter_upwards [h] with p hp
  change rProjection D r f p=({r}:Set Γ).indicator (fun _=>1) p.2*f p at hp
  rw [hp]
  by_cases hx:p.2=r <;> simp [hx]

lemma xProjection_commutes_VN (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (S:Set (RealMat d)) (hS:MeasurableSet S) :
    (xProjection (Γ:=Γ) D S hS).comp T=T.comp (xProjection (Γ:=Γ) D S hS) :=
  by
    apply (Set.mem_centralizer_iff.mp hT)
    unfold xProjection
    exact orbitFixedMultiplier_mem_centralizer D hD _ _ _

lemma rProjection_commutes_VN (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (r:Γ) :
    (rProjection D r).comp T=T.comp (rProjection D r) :=
  by
    apply (Set.mem_centralizer_iff.mp hT)
    unfold rProjection
    exact orbitFixedMultiplier_mem_centralizer D hD _ _ _

lemma xProjection_localBasis (S E:Set (RealMat d)) (hS:MeasurableSet S) (hE:MeasurableSet E)
    (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    xProjection D S hS (orbitLocalBasis D hD E hE hEf t)=
      orbitLocalBasis D hD (E∩S) (hE.inter hS) ((measure_mono inter_subset_left).trans_lt hEf) t := by
  apply Lp.ext
  filter_upwards [xProjection_ae D S hS (orbitLocalBasis D hD E hE hEf t),
    orbitLocalBasis_ae D hD E hE hEf t,orbitLocalBasis_ae D hD (E∩S) (hE.inter hS)
      ((measure_mono inter_subset_left).trans_lt hEf) t] with p h1 h2 h3
  rw [h1,h2,h3]
  by_cases hS':p.1.1.val∈S <;> by_cases hE':p.1.1.val∈E <;>
    by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;> simp [localizedBasisSet,hS',hE',ht,hr]

lemma rProjection_localBasis (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    rProjection D 1 (orbitLocalBasis D hD E hE hEf t)=orbitLocalBasis D hD E hE hEf t := by
  apply Lp.ext
  filter_upwards [rProjection_ae D 1 (orbitLocalBasis D hD E hE hEf t),
    orbitLocalBasis_ae D hD E hE hEf t] with p h1 h2
  rw [h1,h2]
  by_cases h:p.2=1 <;> simp [localizedBasisSet,h]

lemma tensor_localBasis_support (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (t:Γ) :
    ∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D, (p.1.1.val∉E∨p.2≠1) →
      T (orbitLocalBasis D hD E hE hEf t) p=0 := by
  let v:=orbitLocalBasis D hD E hE hEf t
  have hx := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v)
      (xProjection_commutes_VN D hD T hT E hE)
  have hr := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v)
      (rProjection_commutes_VN D hD T hT 1)
  change xProjection D E hE (T v)=T (xProjection D E hE v) at hx
  change rProjection D 1 (T v)=T (rProjection D 1 v) at hr
  have hX:xProjection D E hE v=v:=by dsimp only [v]; rw [xProjection_localBasis D hD E E hE hE hEf t]; simp only [inter_self]
  have hR:rProjection D 1 v=v:=rProjection_localBasis D hD E hE hEf t
  rw [hX] at hx
  rw [hR] at hr
  have hx' := xProjection_ae D E hE (T v)
  have hr' := rProjection_ae D 1 (T v)
  rw [hx] at hx'
  rw [hr] at hr'
  filter_upwards [hx',hr'] with p hxp hrp hp
  rcases hp with h|h
  · simpa [h] using hxp
  · simpa [h] using hrp

end
end R407
