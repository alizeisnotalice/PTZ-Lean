import R407.ActualRegularFourier
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

section Generic
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ:Measure X} {ν:Measure Y}
variable (e:X→Y) (he:MeasurableEmbedding e) (hp:MeasurePreserving e μ ν)

/-- Isometric and onto L² pullback across an actual measurable embedding
whose pushed measure is the entire target measure, allowing conull images. -/
def lpPullbackEmbedding : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ e hp (p:=2) (E:=ℂ)
  have hsurj:Function.Surjective T := by
    intro f
    let g:Y→ℂ:=Function.extend e (⇑f) (fun _=>0)
    have hg:Measurable g:=he.measurable_extend (Lp.stronglyMeasurable f).measurable measurable_const
    have hG:∀x,g (e x)=f x:=he.injective.extend_apply _ _
    have henergy:∫⁻y,‖g y‖ₑ^2 ∂ν<∞ := by
      rw [←hp.lintegral_comp_emb he]
      simp_rw [hG]
      rw [←actualLp2_energy f]
      exact ENNReal.ofReal_lt_top
    let hf:=memLp2_of_energy hg henergy
    refine ⟨hf.toLp g,?_⟩
    apply Lp.ext
    have h1:=Lp.coeFn_compMeasurePreserving (hf.toLp g) hp
    have h2:=hp.quasiMeasurePreserving.ae hf.coeFn_toLp
    filter_upwards [h1,h2] with x hx1 hx2
    change Lp.compMeasurePreserving e hp (hf.toLp g) x=f x
    rw [hx1]
    change hf.toLp g (e x)=f x
    rw [hx2,hG]
  exact LinearIsometryEquiv.ofSurjective T hsurj

lemma lpPullbackEmbedding_ae (q:Lp ℂ 2 ν) :
    (lpPullbackEmbedding e he hp q:X→ℂ)=ᵐ[μ] fun x=>q (e x) :=
  Lp.coeFn_compMeasurePreserving q hp
end Generic

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩
local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

lemma realDualAct_mul (g h:Γ) (x:RealMat d) :
    realDualAct ρ (g*h) x=realDualAct ρ g (realDualAct ρ h x) := by
  unfold realDualAct
  rw [←dualRep_act_eq,←dualRep_act_eq,←dualRep_act_eq,matrixAction_mul]

def orbitDomainMeasure (D:Set (RealMat d)) : Measure D :=
  Measure.comap ((↑):D→RealMat d) volume

def orbitProductMeasure (D:Set (RealMat d)) : Measure ((D×Γ)×Γ) :=
  ((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count

def fullOrbitCoords (D:Set (RealMat d)) (p:(D×Γ)×Γ) : RealMat d×Γ :=
  (realDualAct ρ p.1.2 p.1.1.val,p.1.2*p.2)

theorem fullOrbitCoords_measurePreserving (D:Set (RealMat d)) (hD:MeasurableSet D)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    MeasurePreserving (fullOrbitCoords ρ D) (orbitProductMeasure (Γ:=Γ) D)
      ((volume:Measure (RealMat d)).prod Measure.count) := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let O:D×Γ→RealMat d:=fun p=>realDualAct ρ p.2 p.1.val
  have hO:Measurable O:=measurable_from_prod_countable (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hOp:MeasurePreserving O ((orbitDomainMeasure D).prod (Measure.count:Measure Γ)) volume := by
    refine ⟨hO,?_⟩
    apply Measure.ext
    intro S hS
    let h:RealMat d→ℝ≥0∞:=S.indicator (fun _=>1)
    have hh:Measurable h:=measurable_const.indicator hS
    have h1:=hdis h hh
    have hE:(∫⁻x,h x ∂volume)=(volume:Measure (RealMat d)) S := by simp [h,lintegral_indicator hS]
    have hp := lintegral_prod (μ:=orbitDomainMeasure D) (ν:=(Measure.count:Measure Γ)) (fun p:D×Γ=>h (O p)) (hh.comp hO).aemeasurable
    simp_rw [lintegral_count] at hp
    have hsub:=lintegral_subtype_comap (μ:=volume) hD (fun x=>∑'g:Γ,h (realDualAct ρ g x))
    have hR:(∫⁻p:D×Γ,h (O p) ∂(orbitDomainMeasure D).prod Measure.count)=
      ∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume := by rw [hp,←hsub]; rfl
    have hI:(fun p:D×Γ=>h (O p))=(O⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) := by
      funext p; by_cases hp:O p∈S <;> simp [h, hp]
    rw [hE,←hR,hI,lintegral_indicator (hO hS),lintegral_const,one_mul,Measure.restrict_apply_univ] at h1
    rw [Measure.map_apply hO hS]
    exact h1.symm
  have hgm:Measurable (fun p:(D×Γ)×Γ=>p.1.2*p.2) :=
    measurable_of_countable (fun uv:Γ×Γ=>uv.1*uv.2) |>.comp (measurable_fst.snd.prodMk measurable_snd)
  exact hOp.skew_product (g:=fun p r=>p.2*r) hgm
    (Eventually.of_forall (fun p=>(measurePreserving_mul_left Measure.count p.2).map_eq))

lemma fullOrbitCoords_embedding (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
    (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) :
    MeasurableEmbedding (fullOrbitCoords ρ D) := by
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x:=by simpa only [orbitMap,dualRep_act_eq] using hU
  have hbij:=orbitMap_bijective (dualRep ρ) D hDX hU'
  have hO:Measurable (fun p:D×Γ=>realDualAct ρ p.2 p.1.val) :=
    measurable_from_prod_countable (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hm:Measurable (fullOrbitCoords ρ D) := (hO.comp measurable_fst).prodMk
    ((measurable_of_countable (fun uv:Γ×Γ=>uv.1*uv.2)).comp (measurable_fst.snd.prodMk measurable_snd))
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  apply hm.measurableEmbedding
  intro p q he
  have hP : p.1=q.1 := by
    apply hbij.1
    apply Subtype.ext
    simpa only [orbitMap,dualRep_act_eq] using congrArg Prod.fst he
  have hQ: p.2=q.2 := by
    have h:=congrArg Prod.snd he
    change p.1.2*p.2=q.1.2*q.2 at h
    rw [hP] at h
    exact mul_left_cancel h
  exact Prod.ext hP hQ

abbrev orbitHilbert (D:Set (RealMat d)) := Lp ℂ 2 (orbitProductMeasure (Γ:=Γ) D)

def actualOrbitHilbertEquiv (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
    (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ) D :=
  (actualGroupPartialFourier ρ).trans
    (lpPullbackEmbedding (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
      (fullOrbitCoords_measurePreserving ρ D hD hdis))

end
end R407
