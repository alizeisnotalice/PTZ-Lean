import R407.ActualTraceBochnerIso
import R407.ActualFieldNormExact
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
variable (p:ℝ)[Fact (1≤p)] (m:Γ→ℂ)

def sparseSchurSimple (q:FiniteCoreSimple (Γ:=Γ) D):FiniteCoreSimple (Γ:=Γ) D:=by
  refine ⟨q.val.map (coreSchur m),?_⟩
  apply (measure_mono _).trans_lt q.property
  intro x hx
  change q.val x≠0
  intro hz
  apply hx
  change coreSchur m (q.val x)=0
  rw [hz]
  ext z
  simp

lemma completedSchur_coreValue {C:ℝ}(h:finiteLabelSchurBound m p C)(a:Γ×Γ→₀ℂ):
    completedSchur m p h (coreValueCompletion p a)=coreValueCompletion p (coreSchur m a):=
  completedSchurAdd_coe m p h (a:ActualSchattenCore Γ p)

lemma fieldSchur_sparseSimple {C:ℝ}(h:finiteLabelSchurBound m p C)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualFieldSchur m p (orbitDomainMeasure D) h (coreSimpleFieldMap D p q)=
      coreSimpleFieldMap D p (sparseSchurSimple D m q) :=by
  let r:=sparseSchurSimple D m q
  apply Lp.ext
  filter_upwards [actualFieldSchur_ae m p (orbitDomainMeasure D) h (coreSimpleFieldMap D p q),
    MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
    MemLp.coeFn_toLp (coreSimpleValue_memLp D p r.val r.property)] with x h1 h2 h3
  rw [h1]
  change completedSchur m p h (coreSimpleBochner D p q.val q.property x)=coreSimpleBochner D p r.val r.property x
  change coreSimpleBochner D p q.val q.property x=_ at h2
  change coreSimpleBochner D p r.val r.property x=_ at h3
  rw [h2,h3]
  exact completedSchur_coreValue p m h (q.val x)

/-- Realized operator on the actual finite-trace VN Lp Banach completion.
The transfer is an actual isometric equivalence, not an arbitrary oracle. -/
def actualAmbientSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p:=
  let e:=actualTraceBochnerEquiv (Γ:=Γ) D hD p
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((actualFieldSchur m p (orbitDomainMeasure D) h).comp e.toLinearIsometry.toContinuousLinearMap)

lemma actualAmbientSchur_apply {C:ℝ}(h:finiteLabelSchurBound m p C)(x:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    actualAmbientSchur D hD p m h x=(actualTraceBochnerEquiv D hD p).symm
      (actualFieldSchur m p (orbitDomainMeasure D) h (actualTraceBochnerEquiv D hD p x)):=rfl

/-- Exact action on the genuine finite spatial core, hence on the original
finite Haar convolution coefficient witnesses. -/
theorem actualAmbientSchur_on_simple {C:ℝ}(h:finiteLabelSchurBound m p C)(q:FiniteCoreSimple (Γ:=Γ) D):
    actualAmbientSchur D hD p m h ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=
      ((coreSimpleTraceMap D hD p (sparseSchurSimple D m q)):ActualTraceLpCompletion D hD p):=by
  rw [actualAmbientSchur_apply,actualTraceBochnerEquiv_on_simple,fieldSchur_sparseSimple D p m h]
  apply (actualTraceBochnerEquiv D hD p).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualTraceBochnerEquiv_on_simple]

/-- Exact ordinary operator norm, given one nonnull finite spatial cell. -/
theorem actualAmbientSchur_norm_eq {C:ℝ}(h:finiteLabelSchurBound m p C)
    (E:Set D)(hE:MeasurableSet E)(hE0:orbitDomainMeasure D E≠0)(hEf:orbitDomainMeasure D E≠∞):
    ‖actualAmbientSchur D hD p m h‖=‖completedSchur m p h‖ :=by
  let e:=actualTraceBochnerEquiv (Γ:=Γ) D hD p
  let F:=actualFieldSchur m p (orbitDomainMeasure D) h
  let T:=actualAmbientSchur D hD p m h
  have hEq:‖T‖=‖F‖:=by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
      intro x
      change ‖T x‖≤‖F‖*‖x‖
      rw [actualAmbientSchur_apply,LinearIsometryEquiv.norm_map]
      exact (F.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
      intro y
      have h1:‖T (e.symm y)‖≤‖T‖*‖e.symm y‖:=T.le_opNorm _
      change ‖e.symm (F (e (e.symm y)))‖≤‖T‖*‖e.symm y‖ at h1
      simpa only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using h1
  exact hEq.trans (actualFieldSchur_norm_eq m p (orbitDomainMeasure D) hE hE0 hEf h)

end
end R407
