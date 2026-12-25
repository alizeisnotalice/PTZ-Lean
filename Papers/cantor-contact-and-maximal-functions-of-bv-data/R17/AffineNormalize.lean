import R17.PotentialPacketReceiver
import R17.DensityErrorScaling

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def shiftedInput (c:X d) (g:X d→ℝ) (x:X d):ℝ:=g (c+x)

lemma shiftedInput_contDiff {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c:X d):
    ContDiff ℝ 1 (shiftedInput c g):=hg.comp (by fun_prop)

lemma shiftedInput_compact {g:X d→ℝ} (hg:HasCompactSupport g) (c:X d):
    HasCompactSupport (shiftedInput c g):=by
  refine HasCompactSupport.of_support_subset_isCompact (hg.image (f:=fun x:X d=>x-c) (by fun_prop)) ?_
  intro x hx
  refine ⟨c+x,subset_tsupport g hx,?_⟩
  change c+x-c=x;abel

lemma shiftedInput_lipschitz {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g) (c:X d):
    LipschitzWith K (shiftedInput c g):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=hg.dist_le_mul (c+x) (c+y)
  simpa [shiftedInput] using H

lemma shiftedInput_fderiv {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c x:X d):
    fderiv ℝ (shiftedInput c g) x=fderiv ℝ g (c+x):=by
  have H:=(hg.differentiable (by norm_num) (c+x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_add c)
  simpa [shiftedInput,ContinuousLinearMap.comp_id] using H.fderiv

def normalizedInput (c:X d) (s:ℝ) (g:X d→ℝ):X d→ℝ:=dilateInput s (shiftedInput c g)

lemma normalizedInput_contDiff {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c:X d) (s:ℝ):
    ContDiff ℝ 1 (normalizedInput c s g):=by
  unfold normalizedInput
  exact (shiftedInput_contDiff hg c).comp (by fun_prop)

lemma normalizedInput_compact {g:X d→ℝ} (hS:HasCompactSupport g) (c:X d) {s:ℝ} (hs:0<s):
    HasCompactSupport (normalizedInput c s g):=by
  unfold normalizedInput
  let f:=shiftedInput c g
  have hf:=shiftedInput_compact hS c
  refine HasCompactSupport.of_support_subset_isCompact (hf.image (f:=fun x:X d=>s⁻¹ • x) (by fun_prop)) ?_
  intro x hx
  refine ⟨s • x,subset_tsupport f hx,?_⟩
  simp [smul_smul,hs.ne']

lemma normalizedInput_fderiv {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (c x:X d) {s:ℝ} (hs:0<s):
    fderiv ℝ (normalizedInput c s g) x=s • fderiv ℝ g (c+s • x):=by
  unfold normalizedInput
  rw [fderiv_dilate hs.ne',shiftedInput_fderiv hg]

def shiftedDensityError {β:X d→ℝ} {D:ℝ} (E:DensityError β D) (c:X d):
    DensityError (shiftedInput c β) D where
  integrable:=by
    change Integrable (β ∘ fun x:X d=>c+x) volume
    exact (measurePreserving_add_left (volume:Measure (X d)) c).integrable_comp_emb
      (measurableEmbedding_addLeft _) |>.mpr E.integrable
  scale:=E.scale
  scale_pos:=E.scale_pos
  scale_le:=E.scale_le
  anchor:=E.anchor-c
  support_diameter:=by
    intro x hx
    have H:=E.support_diameter (c+x) (show c+x∈Function.support β from hx)
    have he:x-(E.anchor-c)=c+x-E.anchor:=by abel
    rwa [dist_eq_norm,he,←dist_eq_norm]
  zero_mass:=by
    intro h
    unfold shiftedInput
    rw [integral_add_left_eq_self,E.zero_mass h]

lemma shiftedDensityError_cost {β:X d→ℝ} {D:ℝ} (E:DensityError β D) (c:X d):
    errorCost (shiftedDensityError E c)=errorCost E:=by
  unfold errorCost
  change Real.sqrt E.scale*(∫x,|β (c+x)| ∂volume)=_
  have H:=(measurePreserving_add_left (volume:Measure (X d)) c).integral_comp
    (measurableEmbedding_addLeft c) (fun x:X d=>|β x|)
  rw [H]

def affineDensity (c:X d) (s:ℝ) (β:X d→ℝ):X d→ℝ:=dilateDensity s (shiftedInput c β)

def affineDensityError {β:X d→ℝ} {s D:ℝ} (hs:0<s) (E:DensityError β (s*D)) (c:X d):
    DensityError (affineDensity c s β) D:=normalizeDensityError hs (shiftedDensityError E c)

lemma affineDensityError_cost {β:X d→ℝ} {s D:ℝ} (hs:0<s) (E:DensityError β (s*D)) (c:X d):
    errorCost (affineDensityError hs E c)=(s*(s^d)⁻¹)*errorCost E:=by
  unfold affineDensityError
  rw [normalizeDensityError_cost hs,shiftedDensityError_cost]

lemma affineDensity_measurable {β:X d→ℝ} (hβ:Measurable β) (c:X d) (s:ℝ):
    Measurable (affineDensity c s β):=by
  unfold affineDensity dilateDensity shiftedInput
  exact measurable_const.mul (hβ.comp (measurable_const.add (measurable_const.smul measurable_id)))

end
end R17
