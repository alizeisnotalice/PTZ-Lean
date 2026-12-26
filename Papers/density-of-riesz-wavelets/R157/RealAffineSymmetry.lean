import R157.FrequencySymmetry
import R157.AffineIntegerComposition
import R157.ActualLatticeDensity
namespace R157
open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 900000
variable {d:ℕ}
lemma translateAct_real (k:ZVec (d+1))(f:FreqL2 (d+1))(hf:realLp f):
    realLp (translateAct k f):=by
  rw [realLp_iff_ae] at hf ⊢
  have h1:=translateAct_ae k f
  have h2:=(measurePreserving_add_right volume (latticeVec k)).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [h1,h2] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1,h2]

lemma actualSpatialAffine_real (A:Aut (d+1))(i:ℤ)(k:ZVec (d+1)){f:FreqL2 (d+1)}
    (hf:realLp f):realLp (actualSpatialAffine A i k f):=by
  change realLp (normalizedLinearAct (A^i) (translateAct k f))
  exact normalizedLinearAct_real _ _ (translateAct_real k f hf)

lemma conjugationLp_complex_smul (z:ℂ)(f:FreqL2 (d+1)):
    conjugationLp (z•f)=conj z•conjugationLp f:=by
  apply Lp.ext
  filter_upwards [conjugationLp_ae (z•f),Lp.coeFn_smul z f,
    Lp.coeFn_smul (conj z) (conjugationLp f),conjugationLp_ae f] with x h1 h2 h3 h4
  rw [h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul,map_mul]

end
end R157
