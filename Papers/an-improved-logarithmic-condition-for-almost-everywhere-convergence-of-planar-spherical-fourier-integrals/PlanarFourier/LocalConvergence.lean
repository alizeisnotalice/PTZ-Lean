import PlanarFourier.LocalCommutatorActual
import PlanarFourier.AllRealConvergence

/- Canonical consolidated source component: PlanarFourier.LocalConvergence -/


namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual Metric
open scoped Classical ENNReal FourierTransform SchwartzMap RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma S_add (f g:ActualL2)(r:ℝ)(x:E):S (f+g) r x=S f r x+S g r x:=by
  simp only [S_eq_inverse,Real.fourierIntegralInv_eq',map_add]
  let K:E→ℂ:=fun ξ=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hK:Continuous K:=by unfold K;fun_prop
  have H:(fun ξ=>K ξ• (diskSymbol r ξ*FT (f+g) ξ))=ᵐ[volume]
      fun ξ=>K ξ• (diskSymbol r ξ*FT f ξ)+K ξ• (diskSymbol r ξ*FT g ξ):=by
    filter_upwards [Lp.coeFn_add (FT f) (FT g)] with ξ hξ
    rw [map_add,hξ,Pi.add_apply,mul_add,smul_add]
  have H1: (fun ξ=>K ξ• (diskSymbol r ξ*(FT f+FT g) ξ))=ᵐ[volume]
      fun ξ=>K ξ• (diskSymbol r ξ*FT f ξ)+K ξ• (diskSymbol r ξ*FT g ξ):=by simpa only [map_add] using H
  rw [integral_congr_ae H1]
  have hInt (F:ActualL2):Integrable (fun ξ=>K ξ• (diskSymbol r ξ*FT F ξ)):=by
    have hI:=compact_frequency_integrable (diskSymbol r) (diskSymbol_compact r) F
    exact hI.norm.mono' (hK.measurable.aestronglyMeasurable.smul hI.aestronglyMeasurable) (by filter_upwards;unfold K;simp [norm_smul,Complex.norm_exp])
  exact integral_add (hInt f) (hInt g)

/-- Every compactly supported C∞ cutoff is represented literally as a
Schwartz map; conversely such a Schwartz map is a smooth cutoff. -/
def LocalLogCondition (α:ℝ)(f:ActualL2):Prop:=
  ∀φ:𝓢(E,ℂ),HasCompactSupport (⇑φ)→GlobalLogCondition α (physicalSchwartzMul φ f)

/-- The literal quantification over every compactly supported smooth
complex function is equivalent to our Schwartz representative form.
The checked compact-smooth-to-Schwartz construction is the actual map,
not an additional regularity assumption on the cutoff. -/
def LocalSmoothLogCondition (α:ℝ)(f:ActualL2):Prop:=
  ∀(φ:E→ℂ)(hφ:ContDiff ℝ (↑(⊤:ℕ∞)) φ)(hc:HasCompactSupport φ),
    GlobalLogCondition α (physicalSchwartzMul (R493.actualSchwartzOfCompact φ hφ hc) f)

theorem localLogCondition_iff_smooth (α:ℝ)(f:ActualL2):
    LocalLogCondition α f↔LocalSmoothLogCondition α f:=by
  constructor
  · intro h φ hφ hc
    exact h (R493.actualSchwartzOfCompact φ hφ hc) hc
  · intro h φ hc
    have H:=h (⇑φ) φ.smooth' hc
    have he:R493.actualSchwartzOfCompact (⇑φ) φ.smooth' hc=φ:=by
      ext x
      rfl
    rw [he] at H
    exact H

def localizationCutoff (T:ℝ)(hT:0<T):ContDiffBump (0:E):=
  ⟨T,T+1,hT,by linarith⟩
def localCutoffSchwartz (T:ℝ)(hT:0<T):𝓢(E,ℂ):=
  R493.actualSchwartzOfCompact (fun x:E=>(localizationCutoff T hT x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (localizationCutoff T hT).contDiff)
    (by
      apply HasCompactSupport.intro (isCompact_closedBall (x:=(0:E)) (r:=T+1))
      intro x hx
      change ((localizationCutoff T hT x:ℝ):ℂ)=0
      rw [(localizationCutoff T hT).zero_of_le_dist (show T+1≤dist x 0 from (not_le.mp hx).le),Complex.ofReal_zero])
lemma localCutoffSchwartz_apply (T:ℝ)(hT:0<T)(x:E):
    localCutoffSchwartz T hT x=(localizationCutoff T hT x:ℂ):=rfl
lemma localCutoffSchwartz_compact (T:ℝ)(hT:0<T):HasCompactSupport (⇑ (localCutoffSchwartz T hT)):=by
  apply HasCompactSupport.intro (isCompact_closedBall (x:=(0:E)) (r:=T+1))
  intro x hx
  rw [localCutoffSchwartz_apply,(localizationCutoff T hT).zero_of_le_dist
    (show T+1≤dist x 0 from (not_le.mp hx).le),
    Complex.ofReal_zero]
lemma localCutoffSchwartz_one {T:ℝ}(hT:0<T){x:E}(hx:x∈closedBall (0:E) T):
    localCutoffSchwartz T hT x=1:=by
  rw [localCutoffSchwartz_apply,(localizationCutoff T hT).one_of_mem_closedBall hx,Complex.ofReal_one]
lemma localCutoffSchwartz_nested (T:ℝ)(hT:0<T)(x:E):
    localCutoffSchwartz T hT x*(1-localCutoffSchwartz (T+1) (by positivity) x)=0:=by
  by_cases h:x∈closedBall (0:E) (T+1)
  · rw [localCutoffSchwartz_one (by positivity) h,sub_self,mul_zero]
  · rw [localCutoffSchwartz_apply,(localizationCutoff T hT).zero_of_le_dist
      (by change T+1≤dist x 0;exact (not_le.mp h).le),Complex.ofReal_zero,zero_mul]

lemma local_integer_on_ball (h11:ManuscriptThm11){α:ℝ}(hα:0<α)(f:ActualL2)
    (hf:LocalLogCondition α f)(T:ℝ)(hT:0<T):
    ∀ᵐx∂ (volume.restrict (closedBall (0:E) T)),Tendsto (fun n:ℕ=>S f n x) atTop (𝓝 (f x)):=by
  let χ:=localCutoffSchwartz T hT
  let φ:=localCutoffSchwartz (T+1) (by positivity)
  let V:=physicalSchwartzMul φ f
  let U:=f-V
  have hV:GlobalLogCondition α V:=hf φ (localCutoffSchwartz_compact _ _)
  have hVlim:=integerConvergence h11 hα V hV
  have hU:∀ᵐx∂ (volume:Measure E),χ x*U x=0:=by
    filter_upwards [Lp.coeFn_sub f V,physicalSchwartzMul_ae φ f] with x hsub hmul
    change χ x*(f-V) x=0
    rw [hsub,Pi.sub_apply,hmul]
    have H:=localCutoffSchwartz_nested T hT x
    change χ x*(1-φ x)=0 at H
    calc
      _=(χ x*(1-φ x))*f x:=by ring
      _=0:=by rw [H,zero_mul]
  have hUlim:=localized_zero_integer χ U hU
  have hR:∀ᵐx∂ (volume.restrict (closedBall (0:E) T)),x∈closedBall (0:E) T:=
    ae_restrict_mem measurableSet_closedBall
  filter_upwards [hR,ae_restrict_of_ae hVlim,ae_restrict_of_ae hUlim,
    ae_restrict_of_ae (physicalSchwartzMul_ae φ f)] with x hx hv hu hvx
  have Hχ:χ x=1:=localCutoffSchwartz_one hT hx
  have Hφ:φ x=1:=localCutoffSchwartz_one (by positivity) (closedBall_subset_closedBall (by linarith) hx)
  have HV:V x=f x:=by simpa [V,Hφ] using hvx
  rw [Hχ] at hu
  simp only [one_mul] at hu
  rw [HV] at hv
  have HS:∀n:ℕ,S f n x=S V n x+S U n x:=by
    intro n
    rw [←S_add]
    congr 1
    unfold U;abel
  simp_rw [HS]
  simpa using hv.add hu

lemma local_integer_global (h11:ManuscriptThm11){α:ℝ}(hα:0<α)(f:ActualL2)
    (hf:LocalLogCondition α f):
    ∀ᵐx∂ (volume:Measure E),Tendsto (fun n:ℕ=>S f n x) atTop (𝓝 (f x)):=by
  have H:∀N:ℕ,∀ᵐx∂ (volume:Measure E),x∈closedBall (0:E) ((N:ℝ)+1)→
      Tendsto (fun n:ℕ=>S f n x) atTop (𝓝 (f x)):=
    fun N=>(ae_restrict_iff' measurableSet_closedBall).mp
      (local_integer_on_ball h11 hα f hf _ (by positivity))
  filter_upwards [ae_all_iff.mpr H] with x hx
  obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
  exact hx N (by rw [Metric.mem_closedBall,dist_zero_right];linarith)

/-- The actual all-positive-real-radii Corollary 1.2, including the
local alternative and the global weight specialization. -/
theorem manuscriptCor12_of_thm11 (h11:ManuscriptThm11)(f:ActualL2)
    (h:∃α:ℝ,0<α∧ (GlobalLogCondition α f∨LocalLogCondition α f)):
    ∀ᵐx∂ (volume:Measure E),Tendsto (fun R:ℝ=>S f R x) atTop (𝓝 (f x)):=by
  obtain ⟨α,hα,hW|hW⟩:=h
  · exact globalCor12_of_thm11 h11 hα f hW
  · filter_upwards [local_integer_global h11 hα f hW,ae_unit_energy_global f] with x hx hu
    exact allReal_of_integer_point f x hx hu

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.S_add
#print axioms PlanarFourier.localCutoffSchwartz_apply
#print axioms PlanarFourier.localCutoffSchwartz_compact
#print axioms PlanarFourier.localCutoffSchwartz_one
#print axioms PlanarFourier.localCutoffSchwartz_nested
#print axioms PlanarFourier.local_integer_on_ball
#print axioms PlanarFourier.local_integer_global
#print axioms PlanarFourier.localLogCondition_iff_smooth
#print axioms PlanarFourier.manuscriptCor12_of_thm11
