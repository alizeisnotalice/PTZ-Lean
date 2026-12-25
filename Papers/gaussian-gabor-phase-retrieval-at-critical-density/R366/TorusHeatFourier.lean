import R366.TorusHeatBounds
import R366.TorusSampleFourier
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance torusHeatFourierMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance torusHeatFourierHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusHeatFourierProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma abelWeight_prod (t:ℝ)(k:Z2):abelWeight t k=Real.exp (-4*Real.pi^2*t*(k.1:ℝ)^2)*
  Real.exp (-4*Real.pi^2*t*(k.2:ℝ)^2) := by
  rw [abelWeight,z2NormSq,←Real.exp_add]
  congr 1;ring

lemma abelWeight_summable {t:ℝ} (ht:0<t):Summable (abelWeight t):=by
  have H:=heatTerm_summable ht
  exact (H.mul_of_nonneg H (fun _=>Real.exp_nonneg _) (fun _=>Real.exp_nonneg _)).congr
    (fun k=>(abelWeight_prod t k).symm)

lemma mFourier_z2 (k:Z2)(z:Torus2):
    UnitAddTorus.mFourier (z2Fin k) z=fourier k.1 (z 0)*fourier k.2 (z 1):=by
  simp [UnitAddTorus.mFourier,z2Fin,Fin.prod_univ_two]

lemma mFourier_z2_norm (k:Z2)(z:Torus2):‖UnitAddTorus.mFourier (z2Fin k) z‖=1:=by
  rw [mFourier_z2,norm_mul]
  simp only [fourier_apply,Circle.norm_coe,mul_one]

lemma heat2_tsum {t:ℝ} (ht:0<t) (z:Torus2):
    heat2 t z=∑' k:Z2,(abelWeight t k:ℂ)*UnitAddTorus.mFourier (z2Fin k) z := by
  unfold heat2 heat1
  have H (u:UnitAddCircle):Summable (fun k:ℤ=>‖(Real.exp (-4*Real.pi^2*t*(k:ℝ)^2):ℂ)*fourier k u‖):=by
    apply (heatTerm_summable ht).congr
    intro k
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),fourier_apply,Circle.norm_coe,mul_one]
  rw [tsum_mul_tsum_of_summable_norm (H _) (H _)]
  apply tsum_congr
  intro k
  rw [abelWeight_prod,mFourier_z2,ofReal_mul]
  ring

lemma z2Fin_neg (k:Z2):z2Fin (-k)= -z2Fin k:=by funext i;fin_cases i <;> simp [z2Fin]

lemma heat2_tsum_neg {t:ℝ} (ht:0<t) (z:Torus2):
    heat2 t z=∑' k:Z2,(abelWeight t k:ℂ)*UnitAddTorus.mFourier (-z2Fin k) z := by
  rw [heat2_tsum ht z,←(Equiv.neg Z2).tsum_eq (fun k:Z2=>(abelWeight t k:ℂ)*UnitAddTorus.mFourier (z2Fin k) z)]
  apply tsum_congr
  intro k
  rw [Equiv.neg_apply,z2Fin_neg]
  congr 2
  simp [abelWeight,z2NormSq]

theorem abel_torus_summable (f:TorusL2) {t:ℝ} (ht:0<t):
    Summable (fun k:Z2=>(abelWeight t k:ℂ)*torusFourier f k):=by
  have H:=abelWeight_summable ht
  apply Summable.of_norm
  apply (H.mul_right ‖torusFourier f‖).of_nonneg_of_le (fun _=>norm_nonneg _) _
  intro k
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (abelWeight_pos t k).le]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) _ _) (abelWeight_pos t k).le

theorem abel_torus_integral (f:TorusL2) {t:ℝ} (ht:0<t):
    (∑' k:Z2,(abelWeight t k:ℂ)*torusFourier f k)=∫ z:Torus2,heat2 t z*f z := by
  let V(k:Z2)(z:Torus2):ℂ := (abelWeight t k:ℂ)*UnitAddTorus.mFourier (-z2Fin k) z*f z
  have hI:Integrable (fun z:Torus2=>f z):=MemLp.integrable (by norm_num) (Lp.memLp f)
  have hN:∀ k z,‖V k z‖=abelWeight t k*‖f z‖ := by
    intro k z
    unfold V
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (abelWeight_pos t k).le,←z2Fin_neg,mFourier_z2_norm,mul_one]
  have hInt:∀ k,Integrable (V k):=by
    intro k
    apply Integrable.mono' (hI.norm.const_mul (abelWeight t k)) _ _
    · unfold V; exact ((continuous_const.mul (UnitAddTorus.mFourier (-z2Fin k)).continuous).aestronglyMeasurable.mul hI.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun z=>(hN k z).le)
  have hS:Summable (fun k:Z2=>∫ z:Torus2,‖V k z‖):=by
    apply ((abelWeight_summable ht).mul_right (∫ z:Torus2,‖f z‖)).congr
    intro k
    simp_rw [hN,integral_const_mul]
  have H:=integral_tsum_of_summable_integral_norm hInt hS
  calc
    _=∑' k:Z2,∫ z:Torus2,V k z := by
      apply tsum_congr
      intro k
      rw [torusFourier_apply,UnitAddTorus.mFourierCoeff,←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by dsimp[V];rw [←mul_assoc])
    _=∫ z:Torus2,∑' k:Z2,V k z:=H
    _=_:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by dsimp[V];rw [tsum_mul_right,←heat2_tsum_neg ht])

end
end R366
