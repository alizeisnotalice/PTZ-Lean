import R366.TorusCoordinates
import R366.CriticalRangeTopology
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def z2Fin : Z2 ≃ (Fin 2→ℤ) where
  toFun k:=![k.1,k.2]
  invFun k:=(k 0,k 1)
  left_inv k:=by simp
  right_inv k:=by funext i;fin_cases i <;> simp

def reindexLp (e:Z2≃(Fin 2→ℤ)) (f:lp (fun _ : Fin 2→ℤ=>ℂ) 2):SampleLp :=
  ⟨fun j=>f (e j), by
    change Memℓp (fun j:Z2=>f (e j)) 2
    rw [memℓp_gen_iff (by norm_num:0<(2:ℝ≥0∞).toReal)]
    exact (e.summable_iff.mpr ((memℓp_gen_iff (by norm_num:0<(2:ℝ≥0∞).toReal)).mp (lp.memℓp f)))⟩

lemma reindexLp_norm (f:lp (fun _ : Fin 2→ℤ=>ℂ) 2):‖reindexLp z2Fin f‖=‖f‖ := by
  have H1:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (reindexLp z2Fin f)
  have H2:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at H1 H2
  have H:=z2Fin.tsum_eq (fun k=>‖f k‖^(2:ℝ))
  simp only [Real.rpow_two] at H
  have hSq:‖reindexLp z2Fin f‖^2=‖f‖^2:=H1.trans (by exact H.trans H2.symm)
  nlinarith [norm_nonneg (reindexLp z2Fin f),norm_nonneg f]

def reindexSample : lp (fun _ : Fin 2→ℤ=>ℂ) 2 →ₗᵢ[ℂ] SampleLp where
  toFun:=reindexLp z2Fin
  map_add' f g:=by apply lp.ext;funext i;rfl
  map_smul' c f:=by apply lp.ext;funext i;rfl
  norm_map' :=reindexLp_norm

def torusFourier : TorusL2 →ₗᵢ[ℂ] SampleLp :=
  reindexSample.comp (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr.toLinearIsometry

lemma torusFourier_apply (f:TorusL2) (k:Z2):
    torusFourier f k=UnitAddTorus.mFourierCoeff f (z2Fin k):=by
  change UnitAddTorus.mFourierBasis.repr f (z2Fin k)=_
  exact UnitAddTorus.mFourierBasis_repr _ _

/-- Actual trigonometric polynomial with prescribed finite Fourier coefficients. -/
def finitePoly (F:Finset Z2) (δ:Z2→ℂ):C(Torus2,ℂ) :=
  ∑ k∈F,δ k • UnitAddTorus.mFourier (z2Fin k)

lemma finitePoly_zero (F:Finset Z2) (δ:Z2→ℂ) (h:∑ k∈F,δ k=0):
    finitePoly F δ 0=0:=by
  unfold finitePoly
  rw [ContinuousMap.sum_apply]
  simpa [UnitAddTorus.mFourier,fourier_eval_zero] using h

lemma finitePoly_samples (F:Finset Z2) (δ:Z2→ℂ) (hout:∀ k∉F,δ k=0)
   (k:Z2):torusFourier ((finitePoly F δ).toLp 2 volume ℂ) k=δ k := by
  have hEq:(finitePoly F δ).toLp 2 volume ℂ =
      ∑ j∈F, δ j • UnitAddTorus.mFourierBasis (d:=Fin 2) (z2Fin j) := by
    unfold finitePoly
    simp only [←ContinuousMap.coe_toLp, map_sum,map_smul,UnitAddTorus.coe_mFourierBasis]
  rw [hEq,map_sum]
  simp only [map_smul,lp.coeFn_sum]
  have He:∀ j:Z2,torusFourier (UnitAddTorus.mFourierBasis (d:=Fin 2) (z2Fin j)) k=(if k=j then 1 else 0):=by
    intro j
    change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierBasis (z2Fin j)) (z2Fin k)=_
    rw [HilbertBasis.repr_self]
    simp [lp.single_apply,Pi.single_apply,z2Fin.injective.eq_iff,eq_comm]
  simp only [Finset.sum_apply]
  simp_rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,He,mul_ite,mul_one,mul_zero]
  by_cases hk:k∈F
  · simp [Finset.sum_ite_eq',hk]
  · simp [Finset.sum_ite_eq',hk,hout k hk]

end
end R366
