import R369.ActualRegularDual
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {ι:Type*} [Fintype ι]
lemma regMass_maximizer_generic (r:ι→ℝ) (ε:ℝ) (U V:Set (ι→ℝ))
    (hU:IsCompact U) (hV:IsCompact V) (hUN:U.Nonempty) (hVN:V.Nonempty):
    ∃ u∈U,∃ v∈V,∀ u'∈U,∀ v'∈V,regMass r ε u' v'≤regMass r ε u v:=by
  let W:Set ((ι→ℝ)×(ι→ℝ)):=U×ˢV
  let G:=fun z:(ι→ℝ)×(ι→ℝ)=>regMass r ε z.1 z.2
  have hW:IsCompact W:=hU.prod hV
  have hN:W.Nonempty:=hUN.prod hVN
  have hG:ContinuousOn G W:=(regMass_continuous r ε).continuousOn
  obtain ⟨z,hz,hmax⟩:=hW.exists_isMaxOn hN hG
  have hz':z.1∈U ∧ z.2∈V:=hz
  refine ⟨z.1,hz'.1,z.2,hz'.2,?_⟩
  intro u hu v hv
  have H:(u,v)∈W:=⟨hu,hv⟩
  change G (u,v)≤G z
  exact hmax H

end
end R369.Actual
