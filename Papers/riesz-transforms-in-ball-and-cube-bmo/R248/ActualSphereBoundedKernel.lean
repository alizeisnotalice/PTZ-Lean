import R248.ActualSphereSpectralL2
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereRhoEnd (d:ℕ):ℝ:=(d:ℝ)/((d:ℝ)+1)
lemma sphereRhoEnd_nonneg (d:ℕ):0≤sphereRhoEnd d:=by unfold sphereRhoEnd;positivity
lemma sphereRhoEnd_lt_one (d:ℕ):sphereRhoEnd d<1:=(div_lt_one (by positivity)).mpr (by linarith)
def sphereRhoClamp (d:ℕ) (r:ℝ):SphereRho:=
  ⟨max 0 (min r (sphereRhoEnd d)),⟨le_max_left _ _,max_lt (by norm_num) ((min_le_right _ _).trans_lt (sphereRhoEnd_lt_one d))⟩⟩
lemma sphereRhoClamp_eq {d:ℕ} {r:ℝ} (hr:0≤r) (hr1:r≤sphereRhoEnd d):
    (sphereRhoClamp d r:ℝ)=r:=by change max 0 (min r (sphereRhoEnd d))=r;rw [min_eq_left hr1,max_eq_right hr]
lemma sphereRhoClamp_cont (d:ℕ):Continuous (sphereRhoClamp d):=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
def sphereDBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereDMap (sphereRhoClamp d r)
def sphereRBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereRadialMap (sphereRhoClamp d r)
def sphereTBoundedMap (d:ℕ) (r:ℝ):C(UnitSphere d×UnitSphere d,Space d):=sphereTangentMap (sphereRhoClamp d r)
lemma sphereDBoundedMap_cont (d:ℕ):Continuous (sphereDBoundedMap d):=(sphereDMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereRBoundedMap_cont (d:ℕ):Continuous (sphereRBoundedMap d):=(sphereRadialMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereTBoundedMap_cont (d:ℕ):Continuous (sphereTBoundedMap d):=(sphereTangentMap_cont d).comp (sphereRhoClamp_cont d)
lemma sphereDBoundedMap_apply {d:ℕ} {r:ℝ} (hr:0≤r) (hr1:r≤sphereRhoEnd d) (u v:UnitSphere d):
    sphereDBoundedMap d r (u,v)=sphereDerivativeKernel r u v:=by
  change sphereDerivativeKernel (sphereRhoClamp d r) u v=_
  rw [sphereRhoClamp_eq hr hr1]
end
end R248.Actual
