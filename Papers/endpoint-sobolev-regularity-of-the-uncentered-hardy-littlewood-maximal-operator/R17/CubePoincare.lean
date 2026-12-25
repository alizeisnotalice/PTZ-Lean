import R17.CubePoincarePair
import R136.BVPoincare
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def realCubeMean {d:ℕ}[Nonempty (Fin d)] (u:BVSpace d→ℝ) (c:BVSpace d) (r:ℝ):ℝ:=
  (volume (openCube c r)).toReal⁻¹*(∫ x in openCube c r,u x)

lemma localIntegrable_cube {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (c:BVSpace d) (r:ℝ):
    IntegrableOn u (openCube c r) volume :=
  by
  by_cases hr:0≤r
  · exact (hu.integrableOn_isCompact (closedCube_isCompact c hr)).mono_set (openCube_subset_closedCube c r)
  · push_neg at hr
    have hE:openCube c r=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i⟩:=inferInstanceAs (Nonempty (Fin d))
      linarith [abs_nonneg (x i-c i),hx i]
    simp [hE]

lemma cube_mean_deviation_bound {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r:ℝ} (hr:0< r):
    ENNReal.ofReal |u x-realCubeMean u c r| ≤ (volume (openCube c r))⁻¹*(∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=by
  let μ:=volume.restrict (openCube c r)
  let v:ℝ≥0∞:=volume (openCube c r)
  have hv0:v≠0:=(openCube_volume_pos c hr).ne'
  have hvt:v≠⊤:=(openCube_volume_lt_top c r).ne
  have hv:0<v.toReal:=ENNReal.toReal_pos hv0 hvt
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,v] using (openCube_volume_lt_top c r)⟩
  have hI:Integrable u μ:=localIntegrable_cube hu c r
  have hE:Integrable (fun y=>u y-u x) μ:=hI.sub (integrable_const _)
  have heq:realCubeMean u c r-u x=v.toReal⁻¹*(∫ y,u y-u x ∂μ):=by
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    simp only [μ,Measure.real_def,Measure.restrict_apply_univ]
    unfold realCubeMean
    change v.toReal⁻¹*(∫ y,u y ∂μ)-u x=v.toReal⁻¹*((∫ y,u y ∂μ)-v.toReal*u x)
    field_simp [hv.ne']
  rw [abs_sub_comm,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvt]
  apply mul_le_mul_left'
  rw [←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  simp only [Real.norm_eq_abs,μ]

/-- Genuine ball BV Poincaré estimate: the mean on the inner open cube is
used and the variation is measured on any strictly larger open cube. -/
theorem bv_poincare_cube {d:ℕ}[Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (c:BVSpace d)
    {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in openCube c r,ENNReal.ofReal |u x-realCubeMean u c r|) ≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R):=by
  let V:=volume (openCube c r)
  have hV0:V≠0:=(openCube_volume_pos c hr).ne'
  have hVt:V≠⊤:=(openCube_volume_lt_top c r).ne
  have hV:volume (openCube (0:BVSpace d) (2*r))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [openCube_volume,openCube_volume,show 2*(2*r)=2*(2*r) by rfl]
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,mul_pow]
  calc
    _≤ ∫⁻ x in openCube c r,V⁻¹*(∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=lintegral_mono (cube_mean_deviation_bound hu c · hr)
    _=V⁻¹*(∫⁻ x in openCube c r,∫⁻ y in openCube c r,ENNReal.ofReal |u y-u x|):=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)
    _≤V⁻¹*((2:ℝ≥0∞)^d*V*(ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R))):=by
      apply mul_le_mul_left'
      rw [←hV]
      exact cube_pair_integral hu G c hr hR
    _=_:=by
      calc
        _=(V⁻¹*V)*((2:ℝ≥0∞)^d*ENNReal.ofReal ((d:ℝ)*(2*r))*G.mass (openCube c R)):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hV0 hVt,one_mul]

end
end R17
