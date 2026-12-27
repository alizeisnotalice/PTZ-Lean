import Caloric.ActualSelectionInfiniteClock
import Caloric.ActualAllPoleBackwardBlock
import Caloric.ActualPeriodicAnchorBudget

/-! Literal reflection of every physical window across the original
absolute block midpoint seven/2. Every scale is reflected and
shifted by its own exact physical duration, with true independent
product law preserved. Thus simultaneous selection from both ends
is a genuine full-measure event. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def sourceClockMirror (B:ℕ)(a:ℝ≥0)(w:IndependentRenewalClocks):IndependentRenewalClocks:=
  fun k=>renewalPhaseShift (-(7/renewalListScale B a k)) (renewalWindowMirror (w k))

lemma renewalWindowMirror_measurable_actual:Measurable renewalWindowMirror:=
  (renewalPhaseShift_measurable 1).comp renewalMirror_measurable

lemma sourceClockMirror_measurable (B:ℕ)(a:ℝ≥0):Measurable (sourceClockMirror B a):=by
  apply measurable_pi_iff.mpr
  intro k
  exact ((renewalPhaseShift_measurable _).comp renewalWindowMirror_measurable_actual).comp (measurable_pi_apply k)

theorem sourceClockMirror_law (B:ℕ)(a:ℝ≥0):
    MeasurePreserving (sourceClockMirror B a) independentRenewalClockMeasure independentRenewalClockMeasure:=by
  refine ⟨sourceClockMirror_measurable B a,?_⟩
  unfold independentRenewalClockMeasure sourceClockMirror
  have hf:∀k:ℕ,Measurable (fun w:RenewalPhase=>renewalPhaseShift (-(7/renewalListScale B a k)) (renewalWindowMirror w)):=
    fun k=>(renewalPhaseShift_measurable _).comp renewalWindowMirror_measurable_actual
  rw [Measure.infinitePi_map_pi (fun _:ℕ=>renewalClockMeasure) hf]
  congr 1
  funext k
  change Measure.map (renewalPhaseShift (-(7/renewalListScale B a k))∘renewalWindowMirror) renewalClockMeasure=_
  rw [←Measure.map_map (renewalPhaseShift_measurable _) renewalWindowMirror_measurable_actual,
    renewalWindowMirror_map,renewalClock_stationary]

lemma renewalWindowMirror_open (w:RenewalPhase)(t:ℝ):
    renewalActualOpenAt t (renewalWindowMirror w)↔renewalActualOpenAt (-t) w:=by
  have h:=renewal_window_reflection w
  change t∈clockOpenWindows 1 (renewalOnset (renewalWindowMirror w))↔
    -t∈clockOpenWindows 1 (renewalOnset w)
  rw [←h]
  rfl

lemma sourceClockMirror_open {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:IndependentRenewalClocks)(k:ℕ)(t:ℝ):
    renewalActualOpenAt (t/renewalListScale B a k) (sourceClockMirror B a w k)↔
      renewalActualOpenAt ((7-t)/renewalListScale B a k) (w k):=by
  unfold sourceClockMirror
  rw [renewalActualOpenAt_covariance,renewalWindowMirror_open]
  congr 1
  ring

theorem sourceClockMirror_infinite_domain {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:IndependentRenewalClocks)(C:Set (Spatial 1)):
    actualBlockReflect 7 '' renewalInfiniteDomain B a w C=
      renewalInfiniteDomain B a (sourceClockMirror B a w) C:=by
  have he(z:SpaceTime 1):
      actualBlockReflect 7 z∉renewalInfiniteDomain B a w C↔
      z∉renewalInfiniteDomain B a (sourceClockMirror B a w) C:=by
    rw [renewalInfiniteDomain_union,renewalInfiniteDomain_union]
    simp only [mem_iUnion,not_exists]
    constructor <;> intro h n
    · have H:=(renewalListDomain_notMem_iff hB ha w C n (actualBlockReflect 7 z)).mp (h n)
      apply (renewalListDomain_notMem_iff hB ha _ C n z).mpr
      exact ⟨H.1,fun k hk hn=>H.2 k hk ((sourceClockMirror_open hB ha w k (timeValue z.2)).mp hn)⟩
    · have H:=(renewalListDomain_notMem_iff hB ha _ C n z).mp (h n)
      apply (renewalListDomain_notMem_iff hB ha w C n (actualBlockReflect 7 z)).mpr
      exact ⟨H.1,fun k hk hn=>H.2 k hk ((sourceClockMirror_open hB ha w k (timeValue z.2)).mpr hn)⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hn
    have hx':= (he (actualBlockReflect 7 x)).mpr hn
    rw [show actualBlockReflect 7 (actualBlockReflect 7 x)=x from actualBlockReflect_involutive 7 x] at hx'
    exact hx' hx
  · intro hz
    refine ⟨actualBlockReflect 7 z,?_,actualBlockReflect_involutive 7 z⟩
    by_contra hn
    exact ((he z).mp hn) hz

theorem sourceClockMirror_block {B:ℕ}(hB:0<B)(w:IndependentRenewalClocks)(C:Set (Spatial 1)):
    actualBlockReflect 7 '' actualSourceBlock C B (renewalPhysicalOnsets B 1 w)=
      actualSourceBlock C B (renewalPhysicalOnsets B 1 (sourceClockMirror B 1 w)):=by
  have he:=sourceClockMirror_infinite_domain hB (by norm_num:0<(1:ℝ≥0)) w C
  have hR:actualBlockReflect 7 '' (renewalInfiniteDomain B 1 w C)ᶜ=
      (renewalInfiniteDomain B 1 (sourceClockMirror B 1 w) C)ᶜ:=by
    rw [image_compl_eq (actualBlockReflect_involutive 7).bijective,he]
  have hTarget:(renewalInfiniteDomain B 1 w C)ᶜ=
      compactAbsorbingTarget C B 1 (renewalPhysicalOnsets B 1 w) none:=by
    simp only [renewalInfiniteDomain,compl_compl,NNReal.coe_one]
  have hTarget':(renewalInfiniteDomain B 1 (sourceClockMirror B 1 w) C)ᶜ=
      compactAbsorbingTarget C B 1 (renewalPhysicalOnsets B 1 (sourceClockMirror B 1 w)) none:=by
    simp only [renewalInfiniteDomain,compl_compl,NNReal.coe_one]
  unfold actualSourceBlock
  rw [←hTarget,←hTarget']
  rw [image_inter (actualBlockReflect_involutive 7).injective,hR]
  congr 1
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    change 0≤7-timeValue v.2∧7-timeValue v.2≤7
    constructor <;> linarith [hv.1,hv.2]
  · intro hz
    refine ⟨actualBlockReflect 7 z,?_,actualBlockReflect_involutive 7 z⟩
    change 0≤7-timeValue z.2∧7-timeValue z.2≤7
    constructor <;> linarith [hz.1,hz.2]

end Caloric.Actual
