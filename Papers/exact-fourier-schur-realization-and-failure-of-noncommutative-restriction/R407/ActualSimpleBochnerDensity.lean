import R407.ActualSimpleCornerReceiver
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

def finiteSimpleIndicator (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)(a:Γ×Γ→₀ℂ):
    FiniteCoreSimple (Γ:=Γ) D:=by
  let q:CoreSimpleFn (Γ:=Γ) D:=SimpleFunc.piecewise E hE (SimpleFunc.const D a) 0
  refine ⟨q,?_⟩
  apply (measure_mono _).trans_lt hEf
  intro x hx
  by_contra he
  exact hx (by simp [q,SimpleFunc.coe_piecewise,he])

lemma fieldMap_simpleIndicator (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)(a:Γ×Γ→₀ℂ):
    coreSimpleFieldMap D p (finiteSimpleIndicator D E hE hEf a)=
      indicatorConstLp (schattenLpExponent p) hE hEf.ne (coreValueCompletion p a) :=by
  let q:=finiteSimpleIndicator D E hE hEf a
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
    indicatorConstLp_coeFn (p:=schattenLpExponent p) (hs:=hE) (hμs:=hEf.ne) (c:=coreValueCompletion p a)] with x h1 h2
  change coreSimpleBochner D p q.val q.property x=_
  change coreSimpleBochner D p q.val q.property x=_ at h1
  rw [h1,h2]
  change coreValueCompletion p (q.val x)=_
  by_cases hx:x∈E
  · simp [q,finiteSimpleIndicator,SimpleFunc.coe_piecewise,hx]
  · simp [q,finiteSimpleIndicator,SimpleFunc.coe_piecewise,hx,coreValueCompletion_zero]

lemma indicatorCoreField_continuous (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞):
    Continuous (fun c:ActualSchattenCompletion Γ p=>indicatorConstLp (schattenLpExponent p) hE hEf.ne c):=by
  have hp0:schattenLpExponent p≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  let C:ℝ:=(orbitDomainMeasure D).real E^(1/(schattenLpExponent p).toReal)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hLip:LipschitzWith ⟨C,hC⟩ (fun c:ActualSchattenCompletion Γ p=>indicatorConstLp (schattenLpExponent p) hE hEf.ne c):=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,indicatorConstLp_sub,norm_indicatorConstLp hp0 ENNReal.ofReal_ne_top,dist_eq_norm]
    change _≤C*‖a-b‖
    unfold C
    rw [mul_comm]
  exact hLip.continuous

abbrev FieldSimpleRange:=LinearMap.range (coreSimpleFieldMap (Γ:=Γ) D p)

lemma indicatorField_mem_closure (E:Set D)(hE:MeasurableSet E)(hEf:orbitDomainMeasure D E<∞)
    (a:ActualSchattenCompletion Γ p):
    indicatorConstLp (schattenLpExponent p) hE hEf.ne a∈(FieldSimpleRange (Γ:=Γ) D p).topologicalClosure :=by
  let R:=FieldSimpleRange (Γ:=Γ) D p
  have hClosed:IsClosed {a:ActualSchattenCompletion Γ p|indicatorConstLp (schattenLpExponent p) hE hEf.ne a∈R.topologicalClosure}:=
    R.isClosed_topologicalClosure.preimage (indicatorCoreField_continuous D p E hE hEf)
  refine UniformSpace.Completion.induction_on a hClosed ?_
  intro x
  have he:=fieldMap_simpleIndicator D p E hE hEf (show Γ×Γ→₀ℂ from x)
  change indicatorConstLp (schattenLpExponent p) hE hEf.ne (coreValueCompletion p x)∈R.topologicalClosure
  rw [←he]
  exact R.le_topologicalClosure ⟨finiteSimpleIndicator D E hE hEf x,rfl⟩

/-- Bochner density of genuine finite-valued finite matrix fields. It
uses density of the actual finite Schatten matrices in their Banach
completion followed by the ordinary Lp indicator induction theorem. -/
theorem coreSimpleFieldMap_denseRange :DenseRange (coreSimpleFieldMap (Γ:=Γ) D p):=by
  let R:=FieldSimpleRange (Γ:=Γ) D p
  let μ:=orbitDomainMeasure D
  let V:=ActualSchattenCompletion Γ p
  let r:=schattenLpExponent p
  let P: (D→V)→Prop:=fun f=>∀ hf:MemLp f r μ,hf.toLp f∈R.topologicalClosure
  have hind:∀ (c:V) ⦃E:Set D⦄,MeasurableSet E→μ E<∞→P (E.indicator fun _=>c):=by
    intro c E hE hEf hf
    exact indicatorField_mem_closure D p E hE hEf c
  have hadd:∀ ⦃f g:D→V⦄,Disjoint (Function.support f) (Function.support g)→MemLp f r μ→MemLp g r μ→P f→P g→P (f+g):=by
    intro f g _ hf hg hPf hPg hfg
    have he:(hfg.toLp (f+g))=hf.toLp f+hg.toLp g:=MemLp.toLp_add hf hg
    rw [he]
    exact R.topologicalClosure.add_mem (hPf hf) (hPg hg)
  have hclosed:IsClosed {f:Lp V r μ|P f}:=by
    convert R.isClosed_topologicalClosure using 1
    ext f
    change (∀ hf:MemLp f r μ,hf.toLp f∈R.topologicalClosure)↔f∈R.topologicalClosure
    simp only [Lp.toLp_coeFn]
    exact ⟨fun h=>h (Lp.memLp f),fun h _=>h⟩
  have hae:∀ ⦃f g:D→V⦄,f=ᵐ[μ]g→MemLp f r μ→P f→P g:=by
    intro f g he hf hPf hg
    rw [←MemLp.toLp_congr hf hg he]
    exact hPf hf
  have hAll:=MemLp.induction (μ:=μ) (p:=r) ENNReal.ofReal_ne_top P hind hadd hclosed hae
  intro f
  have hf:=hAll (Lp.memLp f) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hf
  exact hf

end
end R407
