import Caloric.ActualEllipticStoppedMean
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Real bounded-Borel exit operators and actual nested conditional
law. Important gluing lemma: extend the exit value in an arbitrary
relatively compact inner domain by convex data outside. It satisfies
the local disk submean inequality even at irregular inner boundary
points. The proof stops first in A∩B; no grid regularity or Kellogg
theorem. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
set_option maxHeartbeats 2400000

def ellipticRealExit {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)(x:Spatial n):ℝ:=
  ∫y,f y∂harmonicMeasure D x

theorem ellipticRealExit_measurable {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {f:Spatial n→ℝ}(hf:Measurable f):Measurable (ellipticRealExit D f):=by
  unfold ellipticRealExit
  simp_rw [←ellipticKernel_eq hD]
  exact (hf.stronglyMeasurable.integral_kernel (κ:=ellipticKernel hD)).measurable

theorem ellipticRealExit_integrable {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (x:Spatial n){f:Spatial n→ℝ}(hf:Measurable f){M:ℝ}(hF:∀y,‖f y‖≤M):
    Integrable f (harmonicMeasure D x):=by
  rw [←ellipticKernel_eq hD]
  exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hF)

theorem ellipticRealExit_norm_le {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(x:Spatial n){f:Spatial n→ℝ}{M:ℝ}
    (hF:∀y,‖f y‖≤M):‖ellipticRealExit D f x‖≤M:=by
  letI:=ellipticMeasure_probability_all hn hD hB x
  simpa [ellipticRealExit,Measure.real,measure_univ] using
    (norm_integral_le_of_norm_le_const (μ:=harmonicMeasure D x) (ae_of_all _ hF))

theorem ellipticRealExit_outside {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {f:Spatial n→ℝ}(hf:Measurable f){x:Spatial n}(hx:x∉D):
    ellipticRealExit D f x=f x:=by
  rw [ellipticRealExit,ellipticMeasure_outside_dirac hD hx,integral_dirac _ _]

theorem ellipticRealExit_nested {n:ℕ}{A D:Set (Spatial n)}(hA:IsOpen A)(hD:IsOpen D)
    (hC:Aᶜ.Nonempty)(hSub:A⊆D){f:Spatial n→ℝ}(hf:Measurable f)
    {M:ℝ}(hF:∀y,‖f y‖≤M)(x:Spatial n):
    ellipticRealExit A (ellipticRealExit D f) x=ellipticRealExit D f x:=by
  have hK:(ellipticKernel hD ∘ₖ ellipticKernel hA) x=harmonicMeasure D x:=by
    rw [Kernel.comp_apply,ellipticKernel_eq hA,ellipticKernel_nested hA hD hC hSub]
  have hI:Integrable f ((ellipticKernel hD ∘ₖ ellipticKernel hA) x):=by
    rw [hK]
    exact ellipticRealExit_integrable hD x hf hF
  have he:=Kernel.integral_comp hI
  simp_rw [hK,ellipticKernel_eq] at he
  exact he.symm

theorem ellipticRealExit_mono_ae {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (x:Spatial n){f g:Spatial n→ℝ}(hf:Measurable f)(hg:Measurable g)
    {M N:ℝ}(hF:∀y,‖f y‖≤M)(hG:∀y,‖g y‖≤N)
    (hfg:∀ᵐ y∂harmonicMeasure D x,f y≤g y):
    ellipticRealExit D f x≤ellipticRealExit D g x:=
  integral_mono_ae (ellipticRealExit_integrable hD x hf hF)
    (ellipticRealExit_integrable hD x hg hG) hfg

theorem ellipticRealExit_sub {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)(x:Spatial n)
    {f g:Spatial n→ℝ}(hf:Measurable f)(hg:Measurable g)
    {M N:ℝ}(hF:∀y,‖f y‖≤M)(hG:∀y,‖g y‖≤N):
    ellipticRealExit D (fun y=>f y-g y) x=ellipticRealExit D f x-ellipticRealExit D g x:=
  integral_sub (ellipticRealExit_integrable hD x hf hF)
    (ellipticRealExit_integrable hD x hg hG)

theorem ellipticRealExit_add_const {n:ℕ}(hn:0<n){D:Set (Spatial n)}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(x:Spatial n){f:Spatial n→ℝ}(hf:Measurable f)
    {M:ℝ}(hF:∀y,‖f y‖≤M)(a:ℝ):
    ellipticRealExit D (fun y=>f y+a) x=ellipticRealExit D f x+a:=by
  letI:=ellipticMeasure_probability_all hn hD hB x
  unfold ellipticRealExit
  rw [integral_add (ellipticRealExit_integrable hD x hf hF) (integrable_const a)]
  simp [Measure.real,measure_univ]

theorem ellipticRealExit_convex_ge_all {n:ℕ}(hn:0<n){D K:Set (Spatial n)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)(hK:IsClosed K)
    (hSub:closure D⊆K)(f:Spatial n→ᵇℝ)(hf:ConvexOn ℝ K f)(x:Spatial n):
    f x≤ellipticRealExit D f x:=by
  by_cases hx:x∈D
  · exact ellipticExit_convex_Jensen hn hD hC hB hK hSub f hf hx
  · exact le_of_eq (ellipticRealExit_outside hD f.continuous.measurable hx).symm

theorem ellipticConvexExit_submean {n:ℕ}(hn:0<n)
    {A B K:Set (Spatial n)}(hA:IsOpen A)(hB:IsOpen B)
    (hAc:Aᶜ.Nonempty)(hBc:Bᶜ.Nonempty)
    (hAb:Bornology.IsBounded A)(hBb:Bornology.IsBounded B)
    (hK:IsClosed K)(hAK:closure A⊆K)(hBK:closure B⊆K)
    (g:Spatial n→ᵇℝ)(hg:ConvexOn ℝ K g)(x:Spatial n):
    ellipticRealExit A g x≤ellipticRealExit B (ellipticRealExit A g) x:=by
  let C:=A∩B
  let H:=ellipticRealExit A g
  let V:=ellipticRealExit B H
  have hC:IsOpen C:=hA.inter hB
  have hCc:Cᶜ.Nonempty:=by
    obtain ⟨y,hy⟩:=hAc
    exact ⟨y,fun h=>hy h.1⟩
  have hM:Measurable H:=ellipticRealExit_measurable hA g.continuous.measurable
  have hV:Measurable V:=ellipticRealExit_measurable hB hM
  have hH:∀y,‖H y‖≤‖g‖:=fun y=>ellipticRealExit_norm_le hn hA hAb y g.norm_coe_le_norm
  have hVV:∀y,‖V y‖≤‖g‖:=fun y=>ellipticRealExit_norm_le hn hB hBb y hH
  have hG:∀y,g y≤H y:=ellipticRealExit_convex_ge_all hn hA hAc hAb hK hAK g hg
  have hBstar:∀y,g y≤ellipticRealExit B g y:=
    ellipticRealExit_convex_ge_all hn hB hBc hBb hK hBK g hg
  have hDom:∀y∉C,H y≤V y:=by
    intro y hy
    by_cases hY:y∈B
    · have hYA:y∉A:=fun ha=>hy ⟨ha,hY⟩
      have hE:H y=g y:=ellipticRealExit_outside hA g.continuous.measurable hYA
      rw [hE]
      exact (hBstar y).trans (ellipticRealExit_mono_ae hB y g.continuous.measurable hM
        g.norm_coe_le_norm hH (ae_of_all _ hG))
    · exact le_of_eq (ellipticRealExit_outside hB hM hY).symm
  have hFull:∀ᵐy∂harmonicMeasure C x,H y≤V y:=by
    by_cases hX:x∈C
    · have hS:∀ᵐy∂harmonicMeasure C x,y∈frontier C:=
        ae_iff.mpr (ellipticMeasure_frontier_full hC hX)
      filter_upwards [hS] with y hy
      rw [frontier,hC.interior_eq] at hy
      exact hDom y hy.2
    · rw [ellipticMeasure_outside_dirac hC hX]
      exact (ae_dirac_iff (measurableSet_le hM hV)).mpr (hDom x hX)
  have hE1:ellipticRealExit C H x=H x:=
    ellipticRealExit_nested hC hA hCc inter_subset_left g.continuous.measurable
      g.norm_coe_le_norm x
  have hE2:ellipticRealExit C V x=V x:=
    ellipticRealExit_nested hC hB hCc inter_subset_right hM hH x
  change H x≤V x
  rw [←hE1,←hE2]
  exact ellipticRealExit_mono_ae hC x hM hV hH hVV hFull

#print axioms ellipticRealExit_nested
#print axioms ellipticRealExit_convex_ge_all
#print axioms ellipticConvexExit_submean
end Caloric.Actual
