import R407.ActualLocalizedTrace
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)

def finiteOrbitOp (F:Finset Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  ∑g∈F,(orbitDiagonal D (a g ∘ orbitBase ρ D)
    ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)

lemma finiteOrbitOp_ae (F:Finset Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (finiteOrbitOp ρ D hD a ha C hC F f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>∑g∈F,a g (realDualAct ρ p.1.2 p.1.1.val)*f (orbitShiftMap D g p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [finiteOrbitOp,Finset.sum_empty,ContinuousLinearMap.zero_apply];exact Lp.coeFn_zero ℂ 2 _
  | @insert g F hg ih =>
    have he:finiteOrbitOp ρ D hD a ha C hC (insert g F)=
      (orbitDiagonal D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)+
      finiteOrbitOp ρ D hD a ha C hC F := by simp only [finiteOrbitOp,Finset.sum_insert hg]
    rw [he,ContinuousLinearMap.add_apply]
    have h1:=orbitDiagonal_ae D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D))
      (fun p=>hC g _) (orbitShiftOp D hD g f)
    have h2:=orbitShiftOp_ae D hD g f
    have h3:=Lp.coeFn_add (((orbitDiagonal D (a g ∘ orbitBase ρ D)
      ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g)) f)
      (finiteOrbitOp ρ D hD a ha C hC F f)
    filter_upwards [ih,h1,h2,h3] with p hp0 hp1 hp2 hp3
    rw [hp3,Finset.sum_insert hg]
    change orbitDiagonal D (a g ∘ orbitBase ρ D) ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _) (orbitShiftOp D hD g f) p+
      finiteOrbitOp ρ D hD a ha C hC F f p=_
    rw [hp0,hp1,hp2]
    rfl

lemma finiteOrbitOp_localBasis_ae (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (s:Γ) :
    (finiteOrbitOp ρ D hD a ha C hC F (orbitLocalBasis D hD S hS hSf s):(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈S∧p.2=1 then actualField ρ a p.1.1.val p.1.2 s else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf s
  have h1:=finiteOrbitOp_ae ρ D hD a ha C hC F f
  have h2:∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D,∀g:Γ,
      f (orbitShiftMap D g p)=(localizedBasisSet D S s).indicator (fun _=>1) (orbitShiftMap D g p) :=
    ae_all_iff.mpr (fun g=>(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD S hS hSf s))
  filter_upwards [h1,h2] with p hp1 hp2
  rw [hp1]
  simp_rw [hp2]
  by_cases hS':p.1.1.val∈S <;> by_cases hR:p.2=1
  · have hp (g:Γ) : (localizedBasisSet D S s).indicator (fun _=>(1:ℂ)) (orbitShiftMap D g p) =
        if g=p.1.2*s⁻¹ then 1 else 0 := by
      have hiff:g⁻¹*p.1.2=s↔g=p.1.2*s⁻¹ := by
        constructor
        · intro h
          have hh:=congrArg (fun x:Γ=>g*x*s⁻¹) h
          have he : g*s*s⁻¹=g := by group
          simpa [he,←mul_assoc] using hh.symm
        · rintro rfl
          group
      by_cases hg:g=p.1.2*s⁻¹ <;> simp [localizedBasisSet,orbitShiftMap,hS',hR,hiff,hg]
    simp_rw [hp]
    rw [if_pos ⟨hS',hR⟩]
    by_cases ht:p.1.2*s⁻¹∈F
    · rw [Finset.sum_eq_single_of_mem _ ht]
      · simp [actualField]
      · intro g hg hne; simp [hne]
    · rw [actualField,hF _ ht,Finset.sum_eq_zero]
      intro g hg
      have hne:g≠p.1.2*s⁻¹:=fun h=>ht (h▸hg)
      simp [hne]
  all_goals simp [localizedBasisSet,orbitShiftMap,hS',hR]

-- A direct Fubini receiver for such genuine basis-vector output fields.
include hD in
lemma localBasis_field_energy (q:RealMat d→Γ→ℂ) (hq:∀t,Measurable (fun x=>q x t))
    (S:Set (RealMat d)) (hS:MeasurableSet S) :
    ∫⁻p:(D×Γ)×Γ,‖(if p.1.1.val∈S∧p.2=1 then q p.1.1.val p.1.2 else (0:ℂ))‖ₑ^2 ∂orbitProductMeasure (Γ:=Γ) D =
      ∫⁻x in D∩S,∑'t:Γ,‖q x t‖ₑ^2 ∂volume := by
  let k:((D×Γ)×Γ)→ℝ≥0∞:=fun p=>‖(if p.1.1.val∈S∧p.2=1 then q p.1.1.val p.1.2 else (0:ℂ))‖ₑ^2
  have hk:Measurable k := by
    have hq':Measurable (fun p:D×Γ=>q p.1.val p.2):=measurable_from_prod_countable (fun t=>(hq t).comp measurable_subtype_coe)
    have hset:MeasurableSet {p:(D×Γ)×Γ|p.1.1.val∈S∧p.2=1}:=
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)) hS).inter
        (measurable_snd (measurableSet_singleton (1:Γ)))
    exact ((hq'.comp measurable_fst).ite hset measurable_const).enorm.pow_const 2
  have h1:=lintegral_prod (μ:=(orbitDomainMeasure D).prod (Measure.count:Measure Γ))
    (ν:=(Measure.count:Measure Γ)) k hk.aemeasurable
  have h2 (p:D×Γ) :
      (∫⁻ r:Γ,k (p,r) ∂Measure.count)=(S.indicator (fun x=>‖q x p.2‖ₑ^2)) p.1.val := by
    rw [lintegral_count]
    rw [tsum_eq_single 1]
    · by_cases hx:p.1.val∈S <;> simp [k,hx]
    · intro r hr; simp [k,hr]
  change (∫⁻p,k p ∂((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count)=_
  rw [h1]
  simp_rw [h2]
  have hm:Measurable (fun p:D×Γ=>(S.indicator (fun x=>‖q x p.2‖ₑ^2)) p.1.val) :=
    measurable_from_prod_countable (fun t=>(((hq t).enorm.pow_const 2).indicator hS).comp measurable_subtype_coe)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count]
  have hh : ∀x:D,(∑'t:Γ,(S.indicator (fun y=>‖q y t‖ₑ^2)) x.val)=
      S.indicator (fun y=>∑'t:Γ,‖q y t‖ₑ^2) x.val := by
    intro x
    by_cases hx:x.val∈S <;> simp [hx]
  simp_rw [hh]
  change ∫⁻x:D,S.indicator (fun y=>∑'t:Γ,‖q y t‖ₑ^2) x.val ∂Measure.comap ((↑):D→RealMat d) volume=_
  rw [lintegral_subtype_comap hD,lintegral_indicator hS,Measure.restrict_restrict hS,Set.inter_comm]

theorem finiteOrbitLocalBasis_square (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (S:Set (RealMat d)) (hS:MeasurableSet S) (hSf:(volume:Measure (RealMat d)) S<∞) (s:Γ) :
    ENNReal.ofReal (‖finiteOrbitOp ρ D hD a ha C hC F (orbitLocalBasis D hD S hS hSf s)‖^2)=
      ∫⁻x in D∩S,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
  rw [actualLp2_energy]
  have h:=finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF S hS hSf s
  calc
    _ = ∫⁻p:(D×Γ)×Γ,‖(if p.1.1.val∈S∧p.2=1 then actualField ρ a p.1.1.val p.1.2 s else (0:ℂ))‖ₑ^2 ∂orbitProductMeasure (Γ:=Γ) D := by
      apply lintegral_congr_ae
      filter_upwards [h] with p hp
      rw [hp]
    _ = _ := localBasis_field_energy D hD (fun x t=>actualField ρ a x t s)
      (fun t=>(ha (t*s⁻¹)).comp (realDualAct_measurable ρ t)) S hS

lemma localized_integral_sup (f:RealMat d→ℝ≥0∞) (hf:Measurable f) :
    (⨆S:localizedE d,∫⁻x in D∩S.val,f x ∂volume)=∫⁻x in D,f x ∂volume := by
  apply le_antisymm
  · exact iSup_le (fun S=>lintegral_mono_set inter_subset_left)
  · let T:ℕ→Set (RealMat d):=spanningSets volume
    have hTm:∀n,MeasurableSet (T n):=measurableSet_spanningSets volume
    have hF:(fun x=>⨆n,(T n).indicator f x)=f := by
      funext x
      apply le_antisymm
      · apply iSup_le
        intro n
        by_cases hx:x∈T n <;> simp [hx]
      · have hx:x∈⋃n,T n := by rw [show ⋃n,T n=univ from iUnion_spanningSets volume]; simp
        obtain ⟨n,hn⟩:=mem_iUnion.mp hx
        exact le_iSup_of_le n (by rw [indicator_of_mem hn])
    have hmono : Monotone (fun n=> (T n).indicator f) := by
      intro n m hnm x
      exact indicator_le_indicator_of_subset (monotone_spanningSets volume hnm) (fun _=>zero_le _) x
    have hI:(∫⁻x in D,f x ∂volume)=⨆n,∫⁻x in D∩T n,f x ∂volume := by
      conv_lhs => rw [←hF]
      rw [lintegral_iSup (fun n=>hf.indicator (hTm n)) hmono]
      congr 1
      funext n
      rw [lintegral_indicator (hTm n),Measure.restrict_restrict (hTm n),inter_comm]
    rw [hI]
    exact iSup_le (fun n=>le_iSup_of_le (⟨T n,hTm n,measure_spanningSets_lt_top volume n⟩:localizedE d) le_rfl)

theorem finiteOrbit_trace_square (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0) :
    let Y:=finiteOrbitOp ρ D hD a ha C hC F
    localizedTraceWeight D hD (star Y * Y)=
      ∫⁻x in D,∑'s:Γ,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
  dsimp only
  let Y:=finiteOrbitOp ρ D hD a ha C hC F
  have hInner (v:orbitHilbert (Γ:=Γ) D) :
      Complex.re ⟪v,(star Y * Y) v⟫_ℂ=‖Y v‖^2 := by
    change Complex.re ⟪v,ContinuousLinearMap.adjoint Y (Y v)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖Y v‖:ℝ):ℂ) ^ (2:ℕ))= _
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hrow (s:Γ) : Measurable (fun x:RealMat d=>∑'t:Γ,‖actualField ρ a x t s‖ₑ^2) :=
    Measurable.ennreal_tsum (fun t=>((ha (t*s⁻¹)).comp (realDualAct_measurable ρ t)).enorm.pow_const 2)
  change localizedTraceWeight D hD (star Y * Y)=_
  unfold localizedTraceWeight
  simp_rw [hInner]
  dsimp only [Y]
  simp_rw [finiteOrbitLocalBasis_square ρ D hD a ha C hC F hF]
  rw [iSup_comm]
  have hi (T:Finset Γ) :
      (⨆S:localizedE d,∑s∈T,∫⁻x in D∩S.val,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume)=
      ∑s∈T,∫⁻x in D,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume := by
    simp_rw [←lintegral_finset_sum T (fun s _=>hrow s)]
    exact localized_integral_sup D (fun x=>∑s∈T,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2)
      (Finset.measurable_sum T (fun s _=>hrow s))
  simp_rw [hi,←ENNReal.tsum_eq_iSup_sum,←lintegral_tsum (fun s=>(hrow s).aemeasurable)]

/-- Exact actual square energy on finite-label group convolution fields
for the explicit localized trace functional. The source operator is the
genuine bounded frequency diagonal times regular shift field. -/
theorem finiteOrbit_trace_Plancherel (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    let Y:=finiteOrbitOp ρ D hD a ha C hC F
    localizedTraceWeight D hD (star Y * Y)=∑'g:Γ,∫⁻ξ,‖a g ξ‖ₑ^2 ∂volume := by
  dsimp only
  rw [finiteOrbit_trace_square ρ D hD a ha C hC F hF]
  have hswap (x:RealMat d) : (∑'s:Γ,∑'t:Γ,‖actualField ρ a x t s‖ₑ^2)=
      ∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2:=ENNReal.tsum_comm
  simp_rw [hswap]
  exact actual_field_energy ρ D hdis a ha

end
end R407
